import OMAStatements.S_disk_minimization_conjecture_odd_stecklov_neumann

-- Problem: Disk minimization conjecture for odd Steklov-Neumann eigenvalues
-- Credit: @ywb10150011
-- Source: https://arxiv.org/abs/2509.15975 (Kao, Osting, Tan and Viator, Conjecture 1.6(1))
-- Source: https://arxiv.org/abs/2612.11040v2
-- Credit: Jihua Sun for the first eigenvalue result and the reflection method.

/-!
# Odd Steklov-Neumann eigenvalues on the disk

We use angles of period 2π and unnormalized Lebesgue integrals. The indices of
positive Fourier modes start at zero, so the frequency of mode n is n+1.

The proof proceeds through an extremal problem on the whole circle with
a price per unit length. For each prescribed fraction α we find c,d > 0
such that a mean-zero charge f supported on a set of length M satisfies
Q(f) ≤ (c+dM) ∫ f². The bound is sharp at M = 2πα. We obtain it by weak
compactness, a weighted variance duality, polarization for the logarithmic
kernel, and two reflection comparisons. The even equality case gives a
precise support condition and a nonzero first cosine coefficient.

Write k+1 = 2r and L = c+d(2πα). Odd cosine truncations of the maximizing
profile, dilated by r and multiplied by real modes below r, together with
the constant, give the upper bound rπ/L for the symmetric arcs.

For the reverse inequality, an interval of length πs meeting Γ in length M
is assigned cost cs + 2dM. Split the circle into 2r intervals of cost L/r.
As the initial cut advances by one interval, the determinant of the matrix
of averages changes sign. This selects a charge with zero mean on each
interval. Compactness for the charges allows equality in the infimum to be
handled without assuming that a minimizing polynomial frame exists.

We compare Q with a sum of local cosine forms by integrating resolvents.
At each positive parameter, the loss controls the discrepancy at each
endpoint. Equality forces adjacent endpoint resolvents to agree. Repeated
difference quotients at zero isolate the first mode of the longer interval.
This propagates both activity and equality of lengths, yielding rigidity.
-/

/-! ## Weak limits in real L² -/

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace


variable {ι : Type*} {μ : Measure ℝ} {f g : ℝ → ℝ}

lemma intPair (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => f x * g x) μ := hf.integrable_mul hg

lemma l2inner (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
  rw [hx,hy,Real.inner_apply]

lemma l2norm (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, (f x)^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, l2inner]
  simp_rw [sq]

lemma cs (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ)^2 ≤ (∫ x, (f x)^2 ∂μ) * ∫ x, (g x)^2 ∂μ := by
  rw [← l2inner hf hg,← l2norm hf,← l2norm hg,← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq,sq]
  exact real_inner_mul_inner_self_le _ _

lemma cs_abs (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ √(∫ x, (f x)^2 ∂μ) * √(∫ x, (g x)^2 ∂μ) := by
  rw [← sqrt_mul (integral_nonneg (fun _ => sq_nonneg _)),← sqrt_sq_eq_abs]
  exact sqrt_le_sqrt (cs hf hg)

lemma ultra_limit (U : Ultrafilter ι) {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) (z : ι → X) (hz : ∀ i, z i ∈ K) :
    ∃ x ∈ K, Tendsto z U (𝓝 x) := by
  obtain ⟨x,hx,ht⟩ := hK.ultrafilter_le_nhds (U.map z)
    (by rw [Ultrafilter.coe_map, le_principal_iff,mem_map]; exact Eventually.of_forall hz)
  exact ⟨x,hx, by rwa [Ultrafilter.coe_map] at ht⟩

lemma weak_ball {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : Ultrafilter ι) (x : ι → E) {r : ℝ} (hr : ∀ i, ‖x i‖ ≤ r) :
    ∃ z : E, ‖z‖ ≤ r ∧ ∀ y : E, Tendsto (fun i => ⟪x i,y⟫) U (𝓝 ⟪z,y⟫) := by
  let e := InnerProductSpace.toDual ℝ E
  let j : E → WeakDual ℝ E := fun v => StrongDual.toWeakDual (e v)
  have h (i) : j (x i) ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) r := by
    change e (x i) ∈ Metric.closedBall (0 : StrongDual ℝ E) r
    simpa using hr i
  obtain ⟨w,hw,ht⟩ := ultra_limit U (WeakDual.isCompact_closedBall _ _) _ h
  let z := e.symm (WeakDual.toStrongDual w)
  have he : j z = w := by
    dsimp [j,z]; rw [e.apply_symm_apply]; rfl
  rw [← he] at hw ht
  refine ⟨z,?_,fun y => ((WeakDual.eval_continuous y).tendsto _).comp ht⟩
  change e z ∈ Metric.closedBall (0 : StrongDual ℝ E) r at hw
  simpa using hw

def WeakTo (μ : Measure ℝ) (F : Filter ι) (x : ι → ℝ → ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ g : ℝ → ℝ, MemLp g 2 μ →
    Tendsto (fun i => ∫ t, x i t * g t ∂μ) F (𝓝 (∫ t, f t * g t ∂μ))

lemma weak_limit (U : Ultrafilter ι) (x : ι → ℝ → ℝ) {r : ℝ}
    (hx : ∀ i, MemLp (x i) 2 μ) (hr : ∀ i, (∫ t, (x i t)^2 ∂μ) ≤ r) :
    ∃ z : ℝ → ℝ, MemLp z 2 μ ∧ (∫ t, (z t)^2 ∂μ) ≤ r ∧ WeakTo μ U x z := by
  obtain ⟨v,hv,ht⟩ := weak_ball U (fun i => (hx i).toLp (x i)) (r := √r)
    (fun i => by rw [← sqrt_sq (norm_nonneg _),l2norm];exact sqrt_le_sqrt (hr i))
  have h0 : 0 ≤ r := by
    obtain ⟨i,hi⟩ := (Eventually.of_forall (f := (U : Filter ι)) hr).exists
    exact (integral_nonneg (fun _ => sq_nonneg _)).trans (hr i)
  have he : (Lp.memLp v).toLp v = v := Lp.ext (Lp.memLp v).coeFn_toLp
  refine ⟨v,Lp.memLp v,?_,?_⟩
  · rw [← l2norm (Lp.memLp v),he]
    exact (sq_le_sq₀ (norm_nonneg _) (sqrt_nonneg _)).mpr hv |>.trans_eq (sq_sqrt h0)
  intro g hg
  simp_rw [← l2inner (hx _) hg, ← l2inner (Lp.memLp v) hg,he]
  exact ht _


section
variable [IsFiniteMeasure μ] {a : ι → ℝ → ℝ} {F : Filter ι}

lemma int_two (hf : MemLp f 2 μ) : Integrable f μ := hf.integrable (by norm_num)

lemma weak_const (h : WeakTo μ F a f) :
    Tendsto (fun i => ∫ x, a i x ∂μ) F (𝓝 (∫ x, f x ∂μ)) := by
  simpa using h _ (memLp_const (1:ℝ))

lemma int_ind (f : ℝ → ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    (∫ x, f x * s.indicator (fun _ => (1:ℝ)) x ∂μ) = ∫ x in s, f x ∂μ := by
  rw [← integral_indicator hs]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    by_cases hx : x ∈ s <;> simp [hx])

lemma weak_on (h : WeakTo μ F a f) {s : Set ℝ} (hs : MeasurableSet s) :
    Tendsto (fun i => ∫ x in s, a i x ∂μ) F (𝓝 (∫ x in s, f x ∂μ)) := by
  simpa only [int_ind _ hs] using h _ ((memLp_const (1:ℝ)).indicator hs)

lemma pair_ext (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ s, MeasurableSet s →
     (∫ x, f x * s.indicator (fun _ => 1) x ∂μ) =
       ∫ x, g x * s.indicator (fun _ => 1) x ∂μ) : f =ᵐ[μ] g := by
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun _ _ _ => hf.integrableOn)
    (fun _ _ _ => hg.integrableOn) (fun s hs _ => ?_)
  simpa only [int_ind _ hs] using h s hs

lemma weak_le [F.NeBot] {b : ι → ℝ → ℝ}
    (ha : ∀ i, MemLp (a i) 2 μ) (hb : ∀ i, MemLp (b i) 2 μ)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (h : WeakTo μ F a f) (k : WeakTo μ F b g) (hab : ∀ i, a i ≤ᵐ[μ] b i) :
    f ≤ᵐ[μ] g := by
  apply ae_le_of_forall_setIntegral_le (int_two hf) (int_two hg)
  intro s hs _
  exact le_of_tendsto_of_tendsto (weak_on h hs) (weak_on k hs)
    (Eventually.of_forall fun i => integral_mono_ae (int_two (ha i)).integrableOn
      (int_two (hb i)).integrableOn (ae_restrict_of_ae (hab i)))

lemma weak_id : WeakTo μ F (fun _ => f) f := fun _ _ => tendsto_const_nhds

lemma mul_bdd {C : ℝ} (hf : MemLp f 2 μ) (hg : AEStronglyMeasurable g μ)
    (h : ∀ᵐ x ∂μ, |g x| ≤ C) : MemLp (fun x => f x*g x) 2 μ := by
  refine (hf.norm.mul_const C).mono' (hf.aestronglyMeasurable.mul hg) ?_
  filter_upwards [h] with x hx
  rw [norm_mul,Real.norm_eq_abs (g x)]
  exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)

end

end
end SN

/-! ## Angles, periodic extension and changes of variables -/

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace


abbrev seg (a b : ℝ) := (volume : Measure ℝ).restrict (Ioc a b)
abbrev circ := seg 0 (2*π)
abbrev hemi := seg 0 π

lemma tau : 0 < 2*π := by positivity
lemma in_seg {a b : ℝ} : ∀ᵐ x ∂seg a b, x ∈ Ioo a b := by
  unfold seg
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact ae_restrict_mem measurableSet_Ioo

lemma off_atom {μ : Measure ℝ} [NullSingletonClass μ] (a : ℝ) :
    ∀ᵐ x ∂μ, x ≠ a := by simp [ae_iff]

variable {a b : ℝ} {f g : ℝ → ℝ}

lemma segI (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ x, f x ∂seg a b) = ∫ x in a..b, f x := (intervalIntegral.integral_of_le hab).symm

lemma segInt (hab : a ≤ b) :
    Integrable f (seg a b) ↔ IntervalIntegrable f volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).symm

lemma segOne (hab : a ≤ b) (c : ℝ) :
    (∫ _x, c ∂seg a b) = (b-a)*c := by rw [segI hab,intervalIntegral.integral_const,smul_eq_mul]

lemma segLp (ha : ContinuousOn f (Icc a b)) : MemLp f 2 (seg a b) := by
  have ht : Integrable f (seg a b) := ha.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  exact (memLp_two_iff_integrable_sq ht.aestronglyMeasurable).mpr <|
    (ha.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self

lemma contLp (ha : Continuous f) : MemLp f 2 (seg a b) := segLp ha.continuousOn

lemma contInt (ha : Continuous f) : Integrable f (seg a b) := int_two (contLp ha)

lemma contBound (ha : ContinuousOn f (Icc a b)) :
    ∃ C : ℝ, ∀ᵐ x ∂seg a b, |f x| ≤ C := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
  exact ⟨C, in_seg.mono fun x hx => (Real.norm_eq_abs _).symm.le.trans (hC x (Ioo_subset_Icc_self hx))⟩

lemma mulCont (hf : MemLp f 2 (seg a b)) (hg : Continuous g) :
    MemLp (fun x => f x*g x) 2 (seg a b) := by
  obtain ⟨C,hC⟩ := contBound (a := a) (b := b) hg.continuousOn
  exact mul_bdd hf hg.aestronglyMeasurable hC

abbrev Per (f : ℝ → ℝ) := Function.Periodic f (2*π)
def wrap (f : ℝ → ℝ) : ℝ → ℝ := f ∘ toIocMod tau 0

lemma per_wrap (f : ℝ → ℝ) : Per (wrap f) := (toIocMod_periodic tau 0).comp f

lemma wrap_eq (f : ℝ → ℝ) : wrap f =ᵐ[circ] f := by
  filter_upwards [in_seg] with x hx
  rw [wrap,Function.comp_apply, (toIocMod_eq_self tau).mpr (by
    rw [zero_add]; exact Ioo_subset_Ioc_self hx)]

lemma wrap_Lp (hf : MemLp f 2 circ) : MemLp (wrap f) 2 circ := hf.ae_eq (wrap_eq f).symm

lemma circ_shift (hp : Per f) (c : ℝ) :
    (∫ x in c..c+2*π, f x) = ∫ x, f x ∂circ := by
  rw [hp.intervalIntegral_add_eq c 0,zero_add,segI tau.le]

lemma circ_add (hp : Per f) (c : ℝ) :
    (∫ x, f (c+x) ∂circ) = ∫ x, f x ∂circ := by
  rw [segI tau.le,intervalIntegral.integral_comp_add_left,add_zero,circ_shift hp]

lemma circ_sub (hp : Per f) (c : ℝ) :
    (∫ x, f (c-x) ∂circ) = ∫ x, f x ∂circ := by
  rw [segI tau.le,intervalIntegral.integral_comp_sub_left,sub_zero]
  simpa only [sub_add_cancel] using circ_shift hp (c-2*π)

lemma split_circ (hp : Per f) (hf : Integrable f circ) (c : ℝ) :
    (∫ x, f x ∂circ) = (∫ x, f (c+x) ∂hemi) + ∫ x, f (c-x) ∂hemi := by
  have ht : IntervalIntegrable f volume 0 (0+2*π) := by
    rw [zero_add];exact (segInt tau.le).mp hf
  have hi := hp.intervalIntegrable tau.ne' ht
  rw [segI pi_pos.le,segI pi_pos.le, intervalIntegral.integral_comp_add_left,
    intervalIntegral.integral_comp_sub_left,sub_zero,add_zero,add_comm,
    intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]
  rw [← circ_shift hp (c-π),show c-π+2*π = c+π by ring]

lemma per_int (hp : Per f) (hf : Integrable f circ) (a b : ℝ) :
    IntervalIntegrable f volume a b :=
  hp.intervalIntegrable tau.ne' (t := 0) (by rw [zero_add];exact (segInt tau.le).mp hf) _ _


lemma per_sq (h : Per f) : Per (fun x => f x ^ 2) := fun x => by dsimp only; rw [h x]
lemma per_add (h : Per f) (c : ℝ) : Per (fun x => f (c+x)) :=
  fun x => by dsimp only; rw [← add_assoc,h]
lemma per_sub (h : Per f) (c : ℝ) : Per (fun x => f (c-x)) :=
  fun x => by dsimp only; rw [← sub_sub,h.sub_eq]

lemma per_Lp (hp : Per f) (hf : MemLp f 2 circ) {a b : ℝ} (hab : a ≤ b) :
    MemLp f 2 (seg a b) := by
  have hi := (segInt hab).mpr (per_int hp (int_two hf) a b)
  exact (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mpr
    ((segInt hab).mpr (per_int (per_sq hp) hf.integrable_sq a b))

lemma add_Lp (c : ℝ) (hab : a ≤ b) (hf : MemLp f 2 (seg (c+a) (c+b))) :
    MemLp (fun x => f (c+x)) 2 (seg a b) := by
  have hi (g : ℝ → ℝ) (hg : Integrable g (seg (c+a) (c+b))) :
      Integrable (fun x => g (c+x)) (seg a b) := by
    apply (segInt hab).mpr
    simpa using ((segInt (add_le_add_right hab c)).mp hg).comp_add_left c
  exact (memLp_two_iff_integrable_sq (hi _ (int_two hf)).aestronglyMeasurable).mpr
    (hi _ hf.integrable_sq)

lemma sub_Lp (c : ℝ) (hab : a ≤ b) (hf : MemLp f 2 (seg (c-b) (c-a))) :
    MemLp (fun x => f (c-x)) 2 (seg a b) := by
  have hi (g : ℝ → ℝ) (hg : Integrable g (seg (c-b) (c-a))) :
      Integrable (fun x => g (c-x)) (seg a b) := by
    apply (segInt hab).mpr
    simpa using (((segInt (sub_le_sub_left hab c)).mp hg).comp_sub_left c).symm
  exact (memLp_two_iff_integrable_sq (hi _ (int_two hf)).aestronglyMeasurable).mpr
    (hi _ hf.integrable_sq)

lemma scale_Lp {s : ℝ} (hs : 0 < s) (hab : a ≤ b) (hf : MemLp f 2 (seg (s*a) (s*b))) :
    MemLp (fun x => f (s*x)) 2 (seg a b) := by
  have hi (g : ℝ → ℝ) (hg : Integrable g (seg (s*a) (s*b))) :
      Integrable (fun x => g (s*x)) (seg a b) := by
    apply (segInt hab).mpr
    simpa only [mul_div_cancel_left₀ _ hs.ne'] using
      ((segInt (mul_le_mul_of_nonneg_left hab hs.le)).mp hg).comp_mul_left (c := s)
  exact (memLp_two_iff_integrable_sq (hi _ (int_two hf)).aestronglyMeasurable).mpr
    (hi _ hf.integrable_sq)

lemma plusLp (hp : Per f) (hf : MemLp f 2 circ) (c : ℝ) :
    MemLp (fun x => f (c+x)) 2 circ :=
  add_Lp c tau.le (per_Lp hp hf (by linarith [tau]))

lemma minusLp (hp : Per f) (hf : MemLp f 2 circ) (c : ℝ) :
    MemLp (fun x => f (c-x)) 2 circ :=
  sub_Lp c tau.le (per_Lp hp hf (by linarith [tau]))

lemma toHemi (hf : MemLp f 2 circ) : MemLp f 2 hemi :=
  hf.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc le_rfl (by linarith [pi_pos])) le_rfl)

lemma ae_per {p : ℝ → Prop} (hp : Function.Periodic p (2*π))
    (h : ∀ᵐ x ∂circ, p x) : ∀ᵐ x ∂volume, p x := by
  have ht := (ae_restrict_iff' measurableSet_Ioc).mp h
  have hi (n : ℤ) : ∀ᵐ x ∂volume, x - n • (2*π) ∈ Ioc 0 (2*π) → p (x - n • (2*π)) := by
    simp only [sub_eq_add_neg]
    exact (measurePreserving_add_right volume (-(n • (2*π)))).quasiMeasurePreserving.ae ht
  filter_upwards [ae_all_iff.mpr hi] with x hx
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ioc tau x 0
  rw [zero_add] at hn
  rw [← (hp.zsmul n).sub_eq]; exact hx n hn

lemma ae_plus {p : ℝ → Prop} (c : ℝ) (h : ∀ᵐ x ∂volume, p x) :
    ∀ᵐ x ∂volume, p (c+x) :=
  (measurePreserving_add_left volume c).quasiMeasurePreserving.ae h

lemma ae_minus {p : ℝ → Prop} (c : ℝ) (h : ∀ᵐ x ∂volume, p x) :
    ∀ᵐ x ∂volume, p (c-x) := by
  simp only [sub_eq_add_neg]
  exact (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae (ae_plus c h)

lemma ae_times {p : ℝ → Prop} {s : ℝ} (hs : s ≠ 0) (h : ∀ᵐ x ∂volume, p x) :
    ∀ᵐ x ∂volume, p (s*x) := by
  rw [ae_iff] at h ⊢
  change volume ((fun x => s*x) ⁻¹' {x | ¬p x}) = 0
  rw [Real.volume_preimage_mul_left hs,h,mul_zero]

end
end SN

/-! ## Real Fourier coefficients and Bessel bounds -/

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace


def fr (n : ℕ) : ℝ := ((n+1 : ℕ) : ℝ)
def co (n : ℕ) (x : ℝ) := cos (fr n*x)
def si (n : ℕ) (x : ℝ) := sin (fr n*x)
lemma fr_pos (n : ℕ) : 0 < fr n := by unfold fr; positivity
lemma fr_one (n : ℕ) : 1 ≤ fr n := Nat.one_le_cast.mpr (Nat.succ_pos _)
lemma fr_inj {n m : ℕ} : fr n = fr m ↔ n=m := by simp [fr]
lemma coC (n : ℕ) : Continuous (co n) := by unfold co; fun_prop
lemma siC (n : ℕ) : Continuous (si n) := by unfold si; fun_prop
lemma coM (n : ℕ) : MemLp (co n) 2 circ := contLp (coC n)
lemma siM (n : ℕ) : MemLp (si n) 2 circ := contLp (siC n)
lemma coP (n : ℕ) : Per (co n) := by
  intro x; rw [co,co,mul_add,fr,cos_add_nat_mul_two_pi]
lemma siP (n : ℕ) : Per (si n) := by
  intro x; rw [si,si,mul_add,fr,sin_add_nat_mul_two_pi]
lemma co_add (n : ℕ) (x y : ℝ) : co n (x+y)=co n x*co n y-si n x*si n y := by
  simp only [co,si,mul_add,cos_add]
lemma co_sub (n : ℕ) (x y : ℝ) : co n (x-y)=co n x*co n y+si n x*si n y := by
  simp only [co,si,mul_sub,cos_sub]
lemma si_add (n : ℕ) (x y : ℝ) : si n (x+y)=si n x*co n y+co n x*si n y := by
  simp only [co,si,mul_add,sin_add]
lemma si_sub (n : ℕ) (x y : ℝ) : si n (x-y)=si n x*co n y-co n x*si n y := by
  simp only [co,si,mul_sub,sin_sub]
lemma co_neg (n : ℕ) (x : ℝ) : co n (-x) = co n x := by simp [co]
lemma si_neg (n : ℕ) (x : ℝ) : si n (-x) = -si n x := by simp [si]
lemma co_abs (n : ℕ) (x : ℝ) : |co n x| ≤ 1 := abs_cos_le_one _
lemma si_abs (n : ℕ) (x : ℝ) : |si n x| ≤ 1 := abs_sin_le_one _
lemma co_si (n : ℕ) (x : ℝ) : co n x ^2 + si n x ^2 = 1 := cos_sq_add_sin_sq _
lemma co_zero (n : ℕ) : co n 0 = 1 := by simp [co]
lemma si_zero (n : ℕ) : si n 0 = 0 := by simp [si]
lemma co_pi (n : ℕ) : co n π = (-1:ℝ)^(n+1) := cos_nat_mul_pi _
lemma si_pi (n : ℕ) : si n π = 0 := sin_nat_mul_pi _
lemma der_co (n : ℕ) (x : ℝ) : HasDerivAt (co n) (-(fr n)*si n x) x := by
  convert ((hasDerivAt_id' x).const_mul (fr n)).cos using 1 <;> first | rfl | (simp [si];ring)
lemma der_si (n : ℕ) (x : ℝ) : HasDerivAt (si n) (fr n*co n x) x := by
  convert ((hasDerivAt_id' x).const_mul (fr n)).sin using 1 <;> first | rfl | (simp [co];ring)

lemma cosI {t : ℝ} (ht : t ≠ 0) {p : ℝ} (hp : 0 ≤ p) (h : sin (t*p) = 0) :
    (∫ x, cos (t*x) ∂seg 0 p) = 0 := by
  rw [segI hp,intervalIntegral.integral_comp_mul_left cos ht,integral_cos,h];simp

lemma sinI {t : ℝ} (ht : t ≠ 0) {p : ℝ} (hp : 0 ≤ p) (h : cos (t*p) = 1) :
    (∫ x, sin (t*x) ∂seg 0 p) = 0 := by
  rw [segI hp,intervalIntegral.integral_comp_mul_left sin ht,integral_sin,h];simp

lemma int_co (n : ℕ) : (∫ x, co n x ∂circ) = 0 :=
  cosI (fr_pos n).ne' tau.le (by
    change si n (2*π) = 0
    simpa only [zero_add,si_zero] using siP n 0)

lemma int_si (n : ℕ) : (∫ x, si n x ∂circ) = 0 :=
  sinI (fr_pos n).ne' tau.le (cos_nat_mul_two_pi _)

lemma int_cc_aux {p : ℝ} (hp : 0 ≤ p) (n m : ℕ)
    (hn : si n p = 0) (hm : si m p = 0) :
    (∫ x, co n x * co m x ∂seg 0 p) = if n=m then p/2 else 0 := by
  have h1 : sin ((fr n+fr m)*p) = 0 := by
    rw [add_mul,sin_add]; unfold si at hn hm; rw [hn,hm]; ring
  have h2 : sin ((fr n-fr m)*p) = 0 := by
    rw [sub_mul,sin_sub]; unfold si at hn hm; rw [hn,hm]; ring
  have he (x) : co n x*co m x =
      (cos ((fr n-fr m)*x)+cos ((fr n+fr m)*x))/2 := by
    simp only [co,sub_mul,add_mul,cos_add,cos_sub];ring
  simp_rw [he]
  rw [integral_div, integral_add (contInt (by fun_prop)) (contInt (by fun_prop)),
    cosI (add_pos (fr_pos n) (fr_pos m)).ne' hp h1]
  split_ifs with hnm
  · rw [hnm,sub_self];simp only [zero_mul,cos_zero,segOne hp];ring
  · rw [cosI (sub_ne_zero.mpr (mt fr_inj.mp hnm)) hp h2];ring


lemma si_tau (n : ℕ) : si n (2*π) = 0 := by
  simpa only [zero_add,si_zero] using siP n 0

lemma co_tau (n : ℕ) : co n (2*π) = 1 := cos_nat_mul_two_pi _

lemma int_ss_aux {p : ℝ} (hp : 0 ≤ p) (n m : ℕ)
    (hn : si n p = 0) (hm : si m p = 0) :
    (∫ x, si n x * si m x ∂seg 0 p) = if n=m then p/2 else 0 := by
  have he (x) : si n x*si m x =
      co n x * co m x - cos ((fr n+fr m)*x) := by
    simp only [co,si,add_mul,cos_add];ring
  have h1 : sin ((fr n+fr m)*p) = 0 := by
    rw [add_mul,sin_add]; unfold si at hn hm; rw [hn,hm]; ring
  simp_rw [he]
  rw [integral_sub (intPair (contLp (coC n)) (contLp (coC m))) (contInt (by fun_prop)),
    cosI (add_pos (fr_pos n) (fr_pos m)).ne' hp h1, sub_zero,int_cc_aux hp n m hn hm]

lemma int_cc (n m : ℕ) :
    (∫ x, co n x * co m x ∂circ) = if n=m then π else 0 := by
  rw [int_cc_aux tau.le n m (si_tau _) (si_tau _),mul_div_cancel_left₀ _ two_ne_zero]
lemma int_ss (n m : ℕ) :
    (∫ x, si n x * si m x ∂circ) = if n=m then π else 0 := by
  rw [int_ss_aux tau.le n m (si_tau _) (si_tau _),mul_div_cancel_left₀ _ two_ne_zero]
lemma int_cs (n m : ℕ) : (∫ x, co n x * si m x ∂circ) = 0 := by
  have h := circ_sub (f := fun x => co n x * si m x) ((coP n).mul (siP m)) 0
  simp only [zero_sub,co_neg,si_neg,mul_neg,integral_neg] at h
  linarith
lemma int_sc (n m : ℕ) : (∫ x, si n x * co m x ∂circ) = 0 := by
  simp_rw [mul_comm (si n _),int_cs]
lemma int_hc (n : ℕ) : (∫ x, co n x ∂hemi) = 0 :=
  cosI (fr_pos n).ne' pi_pos.le (si_pi n)
lemma int_hcc (n m : ℕ) :
    (∫ x, co n x * co m x ∂hemi) = if n=m then π/2 else 0 :=
  int_cc_aux pi_pos.le n m (si_pi _) (si_pi _)
lemma int_hss (n m : ℕ) :
    (∫ x, si n x * si m x ∂hemi) = if n=m then π/2 else 0 :=
  int_ss_aux pi_pos.le n m (si_pi _) (si_pi _)

def A (f : ℝ → ℝ) (n : ℕ) := ∫ x, f x * co n x ∂circ
def B (f : ℝ → ℝ) (n : ℕ) := ∫ x, f x * si n x ∂circ
def H (f : ℝ → ℝ) (n : ℕ) := ∫ x, f x * co n x ∂hemi
def J (f : ℝ → ℝ) (n : ℕ) := ∫ x, f x * si n x ∂hemi

def trig (s : Finset ℕ) (a b : ℕ → ℝ) (x : ℝ) :=
  ∑ n ∈ s, (a n * co n x + b n * si n x)

variable {f : ℝ → ℝ}
lemma trigC (s : Finset ℕ) (a b : ℕ → ℝ) : Continuous (trig s a b) :=
  continuous_finsetSum _ (fun n _ => (continuous_const.mul (coC n)).add (continuous_const.mul (siC n)))
lemma trigP (s : Finset ℕ) (a b : ℕ → ℝ) : Per (trig s a b) := by
  intro x;unfold trig; exact Finset.sum_congr rfl (fun n _ => by rw [coP n,siP n])
lemma trigI (s : Finset ℕ) (a b : ℕ → ℝ) : (∫ x, trig s a b x ∂circ) = 0 := by
  unfold trig
  rw [integral_finsetSum _ (fun n _ => contInt (by unfold co si; fun_prop))]
  apply Finset.sum_eq_zero
  intro n _
  rw [integral_add ((int_two (coM _)).const_mul _) ((int_two (siM _)).const_mul _),
    integral_const_mul,integral_const_mul,int_co,int_si];ring

lemma trig_pair (hf : MemLp f 2 circ) (s : Finset ℕ) (a b : ℕ → ℝ) :
    (∫ x, trig s a b x * f x ∂circ) = ∑ n ∈ s, (a n * A f n + b n * B f n) := by
  unfold trig
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ (fun n _ =>
    intPair (contLp (by unfold co si; fun_prop)) hf)]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  simp_rw [add_mul,mul_assoc, mul_comm (co n _) (f _),mul_comm (si n _) (f _)]
  rw [integral_add ((intPair hf (coM n)).const_mul _) ((intPair hf (siM n)).const_mul _),
    integral_const_mul,integral_const_mul];rfl


lemma trigA (s : Finset ℕ) (a b : ℕ → ℝ) (n : ℕ) :
    A (trig s a b) n = if n ∈ s then π*a n else 0 := by
  rw [A,trig_pair (coM n)]
  simp only [A,B,int_cc,int_cs,mul_zero,add_zero,mul_ite]
  simp [mul_comm π]

lemma trigB (s : Finset ℕ) (a b : ℕ → ℝ) (n : ℕ) :
    B (trig s a b) n = if n ∈ s then π*b n else 0 := by
  rw [B,trig_pair (siM n)]
  simp only [A,B,int_ss,int_sc,mul_zero,zero_add,mul_ite]
  simp [mul_comm π]

lemma trigSq (s : Finset ℕ) (a b : ℕ → ℝ) :
    (∫ x, trig s a b x ^2 ∂circ) = π * (∑ n ∈ s, (a n^2+b n^2)) := by
  simp_rw [sq]
  rw [trig_pair (contLp (trigC _ _ _)),Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  rw [trigA,trigB,if_pos hn,if_pos hn];ring

lemma bessel (hf : MemLp f 2 circ) (s : Finset ℕ) :
    ∑ n ∈ s, (A f n^2+B f n^2) ≤ π * (∫ x, f x^2 ∂circ) := by
  let M := ∑ n ∈ s, (A f n^2+B f n^2)
  have h : M^2 ≤ π*M * (∫ x, f x^2 ∂circ) := by
    have h0 := cs (contLp (trigC s (A f) (B f))) hf
    rw [trigSq, trig_pair hf] at h0
    simpa only [M, sq] using h0
  by_cases hp : 0 < M
  · apply le_of_mul_le_mul_left _ hp
    nlinarith only [h]
  · exact (le_of_not_gt hp).trans (mul_nonneg pi_pos.le (integral_nonneg fun _ => sq_nonneg _))

end
end SN

/-! ## A compact quadratic form of order minus one -/

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace


variable {f g : ℝ → ℝ}

def pw (f : ℝ → ℝ) (n : ℕ) := A f n ^2+B f n ^2
def qt (f : ℝ → ℝ) (n : ℕ) := pw f n / fr n
def Q (f : ℝ → ℝ) := ∑' n : ℕ, qt f n

lemma pw_nn (f : ℝ → ℝ) (n : ℕ) : 0 ≤ pw f n := add_nonneg (sq_nonneg _) (sq_nonneg _)
lemma qt_nn (f : ℝ → ℝ) (n : ℕ) : 0 ≤ qt f n := div_nonneg (pw_nn _ _) (fr_pos n).le
lemma qt_le (f : ℝ → ℝ) (n : ℕ) : qt f n ≤ pw f n :=
  div_le_self (pw_nn _ _) (fr_one n)
lemma Qnn (f : ℝ → ℝ) : 0 ≤ Q f := tsum_nonneg (qt_nn _)

lemma sum_pw (hf : MemLp f 2 circ) : Summable (pw f) :=
  summable_of_sum_le (pw_nn f) (bessel hf)
lemma sum_A (hf : MemLp f 2 circ) : Summable (fun n => A f n ^ 2) :=
  .of_nonneg_of_le (fun _ => sq_nonneg _) (fun _ => le_add_of_nonneg_right (sq_nonneg _)) (sum_pw hf)
lemma sum_B (hf : MemLp f 2 circ) : Summable (fun n => B f n ^ 2) :=
  .of_nonneg_of_le (fun _ => sq_nonneg _) (fun _ => le_add_of_nonneg_left (sq_nonneg _)) (sum_pw hf)
lemma sum_qt (hf : MemLp f 2 circ) : Summable (qt f) :=
  .of_nonneg_of_le (qt_nn _) (qt_le _) (sum_pw hf)

lemma Qle (hf : MemLp f 2 circ) :
    Q f ≤ π * (∫ x, f x^2 ∂circ) :=
  ((sum_qt hf).tsum_le_tsum (qt_le _) (sum_pw hf)).trans ((sum_pw hf).tsum_le_of_sum_le (bessel hf))

lemma fr_inv_sq : Summable (fun n => 1 / (fr n)^2) :=
  (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))

lemma sum_abs_div {a : ℕ → ℝ} (h : Summable (fun n => a n ^ 2)) :
    Summable (fun n => |a n| / fr n) := by
  apply Summable.of_nonneg_of_le (fun n => div_nonneg (abs_nonneg _) (fr_pos _).le) _ (h.add fr_inv_sq)
  intro n
  simp only [div_eq_mul_inv,one_mul,← inv_pow]
  nlinarith [sq_nonneg (|a n|-(fr n)⁻¹),sq_abs (a n)]

lemma qt_tail (hf : MemLp f 2 circ) (m : ℕ) :
    |Q f - ∑ n ∈ Finset.range m, qt f n| ≤ π * (∫ x, f x^2 ∂circ) / fr m := by
  have ht : (∑' n, qt f (n+m)) ≤ (∑' n, pw f (n+m)) / fr m := by
    rw [← tsum_div_const]
    exact ((summable_nat_add_iff m).mpr (sum_qt hf)).tsum_le_tsum
      (fun n => div_le_div_of_nonneg_left (pw_nn _ _) (fr_pos m)
        (by unfold fr;gcongr;omega))
      (((summable_nat_add_iff m).mpr (sum_pw hf)).div_const _)
  rw [Q,← (sum_qt hf).sum_add_tsum_nat_add m, add_sub_cancel_left,
    abs_of_nonneg (tsum_nonneg fun _ => qt_nn _ _)]
  apply ht.trans
  apply div_le_div_of_nonneg_right _ (fr_pos _).le
  have h := (sum_pw hf).tsum_le_of_sum_le (bessel hf)
  rw [← (sum_pw hf).sum_add_tsum_nat_add m] at h
  exact (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => pw_nn _ _)).trans h


lemma weak_Q {ι : Type*} {F : Filter ι} {v : ι → ℝ → ℝ} {M : ℝ}
    (hv : ∀ i, MemLp (v i) 2 circ) (hf : MemLp f 2 circ)
    (hb : ∀ i, (∫ x, v i x ^ 2 ∂circ) ≤ M) (ht : WeakTo circ F v f) :
    Tendsto (fun i => Q (v i)) F (𝓝 (Q f)) := by
  have hi (n) : Tendsto (fun i => qt (v i) n) F (𝓝 (qt f n)) :=
    (((ht _ (coM n)).pow 2).add ((ht _ (siM n)).pow 2)).div_const _
  have hz (c : ℝ) : Tendsto (fun n => π*c/fr n) atTop (𝓝 0) := by
    simpa only [fr,Nat.cast_add,Nat.cast_one,mul_zero,mul_one_div]
      using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.const_mul (π*c)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε/3 := by positivity
  obtain ⟨m,hm,hm'⟩ := (((hz M).eventually (gt_mem_nhds he)).and
    ((hz (∫ x, f x^2 ∂circ)).eventually (gt_mem_nhds he))).exists
  have hs : Tendsto (fun i => ∑ n ∈ Finset.range m, qt (v i) n) F
      (𝓝 (∑ n ∈ Finset.range m, qt f n)) := tendsto_finsetSum _ fun n _ => hi n
  filter_upwards [Metric.tendsto_nhds.mp hs (ε/3) he] with i hi'
  have h₁ := (qt_tail (hv i) m).trans_lt <| lt_of_le_of_lt
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hb i) pi_pos.le) (fr_pos _).le) hm
  have h₂ := (qt_tail hf m).trans_lt hm'
  rw [Real.dist_eq] at hi' ⊢
  exact abs_lt.mpr (by constructor <;> linarith [abs_lt.mp h₁,abs_lt.mp h₂,abs_lt.mp hi'])

lemma Q_scale (c : ℝ) (f : ℝ → ℝ) : Q (fun x => c*f x) = c^2 * Q f := by
  rw [Q,Q,← tsum_mul_left]
  apply tsum_congr
  intro n
  simp only [qt,pw,A,B,mul_assoc,integral_const_mul]
  ring

lemma Q_ae (h : f =ᵐ[circ] g) : Q f = Q g := by
  have he (u : ℝ → ℝ) : (∫ x, f x * u x ∂circ) = ∫ x, g x * u x ∂circ :=
    integral_congr_ae (h.mono fun x hx => congrArg (· * u x) hx)
  simp only [Q,qt,pw,A,B,he]

end
end SN

/-! ## Continuous potentials and polarization of the quadratic form -/

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace


variable {f g : ℝ → ℝ}

def VT (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :=
  A f n/fr n * co n x + B f n/fr n * si n x

def V (f : ℝ → ℝ) (x : ℝ) := ∑' n, VT f n x

def bd (f : ℝ → ℝ) (n : ℕ) := |A f n|/fr n + |B f n|/fr n

lemma sum_bd (hf : MemLp f 2 circ) : Summable (bd f) :=
  (sum_abs_div (sum_A hf)).add (sum_abs_div (sum_B hf))
lemma VT_bd (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ‖VT f n x‖ ≤ bd f n := by
  rw [Real.norm_eq_abs,VT,bd]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_div,abs_of_pos (fr_pos n)]
    exact mul_le_of_le_one_right (by have := fr_pos n;positivity) (co_abs n x)
  · rw [abs_mul, abs_div,abs_of_pos (fr_pos n)]
    exact mul_le_of_le_one_right (by have := fr_pos n;positivity) (si_abs n x)

lemma VT_c (f : ℝ → ℝ) (n : ℕ) : Continuous (VT f n) :=
  (continuous_const.mul (coC _)).add (continuous_const.mul (siC _))
lemma Vc (hf : MemLp f 2 circ) : Continuous (V f) :=
  continuous_tsum (VT_c f) (sum_bd hf) (VT_bd f)
lemma Vp (f : ℝ → ℝ) : Per (V f) := by
  intro x; unfold V; apply tsum_congr
  intro n; rw [VT,coP n,siP n];rfl
lemma Vsum (hf : MemLp f 2 circ) (x : ℝ) : HasSum (fun n => VT f n x) (V f x) :=
  (Summable.of_norm_bounded (sum_bd hf) fun i => VT_bd f i x).hasSum

lemma int_series {μ : Measure ℝ} {u : ℕ → ℝ → ℝ} {q : ℕ → ℝ} {w : ℝ → ℝ}
    (hc : ∀ n, Continuous (u n)) (hq : Summable q) (h : ∀ n x, ‖u n x‖ ≤ q n)
    (hu : ∀ x, HasSum (fun n => u n x) (w x)) (hg : Integrable g μ) :
    HasSum (fun n => ∫ x, u n x * g x ∂μ) (∫ x, w x * g x ∂μ) := by
  refine hasSum_integral_of_dominated_convergence (fun n x => q n * ‖g x‖)
    (fun n => (hc n).aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (fun n => Eventually.of_forall fun x => ?_)
    (Eventually.of_forall fun x => hq.mul_right _) ?_
    (Eventually.of_forall fun x => (hu x).mul_right _)
  · rw [norm_mul];exact mul_le_mul_of_nonneg_right (h n x) (norm_nonneg _)
  · simp_rw [tsum_mul_right]
    exact hg.norm.const_mul _

def crossTerm (f g : ℝ → ℝ) (n : ℕ) := (A f n*A g n + B f n*B g n)/fr n
lemma Vpair (hf : MemLp f 2 circ) (hg : MemLp g 2 circ) :
    HasSum (crossTerm f g) (∫ x, V f x * g x ∂circ) := by
  have h := int_series (VT_c f) (sum_bd hf) (VT_bd f) (Vsum hf) (int_two hg)
  convert h using 1
  funext n
  unfold VT
  simp_rw [add_mul,mul_assoc,mul_comm (co n _) (g _),mul_comm (si n _) (g _)]
  rw [integral_add ((intPair hg (coM n)).const_mul _) ((intPair hg (siM n)).const_mul _),
    integral_const_mul,integral_const_mul]
  unfold crossTerm
  change _ = _ * A g n + _ * B g n
  ring

lemma Vself (hf : MemLp f 2 circ) : (∫ x, V f x*f x ∂circ) = Q f := by
  rw [← (Vpair hf hf).tsum_eq]
  simp only [crossTerm,Q,qt,pw,sq]


lemma Vsym (hf : MemLp f 2 circ) (hg : MemLp g 2 circ) :
    (∫ x, V f x*g x ∂circ) = ∫ x, V g x*f x ∂circ := by
  rw [← (Vpair hf hg).tsum_eq,← (Vpair hg hf).tsum_eq]
  exact tsum_congr fun n => by unfold crossTerm; ring

lemma quad_cs {a b c : ℝ} (h : ∀ t : ℝ, 0 ≤ t^2*a + 2*t*b + c) : b^2 ≤ a*c := by
  have hd := discrim_le_zero (a := a) (b := 2*b) (c := c) (fun t => by nlinarith only [h t])
  unfold discrim at hd
  nlinarith only [hd]

lemma Vcs (hf : MemLp f 2 circ) (hg : MemLp g 2 circ) :
    (∫ x, V f x*g x ∂circ)^2 ≤ Q f * Q g := by
  apply quad_cs
  intro t
  apply (((((sum_qt hf).hasSum.mul_left (t^2)).add
    ((Vpair hf hg).mul_left (2*t))).add (sum_qt hg).hasSum)).nonneg
  intro n
  have hu : 0 ≤ ((t*A f n + A g n)^2+(t*B f n + B g n)^2)/fr n :=
    div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (fr_pos n).le
  apply hu.trans_eq
  simp only [qt,pw,crossTerm]; ring

lemma VM (hf : MemLp f 2 circ) : MemLp (V f) 2 circ := contLp (Vc hf)

lemma Vsum_zero (hf : MemLp f 2 circ) : (∫ x, V f x ∂circ) = 0 := by
  have h := Vpair hf (memLp_const (1:ℝ))
  have h0 : crossTerm f (fun _ => 1) = 0 := by
    funext n
    simp [crossTerm,A,B,int_co,int_si]
  rw [h0] at h
  simpa using h.tsum_eq.symm

lemma VA (hf : MemLp f 2 circ) (n : ℕ) : A (V f) n = π*A f n/fr n := by
  rw [A,← (Vpair hf (coM n)).tsum_eq, tsum_eq_single n]
  · simp [crossTerm,A,B,int_cc,int_cs,mul_comm π]
  · intro m h
    simp [crossTerm,A,B,int_cc,int_cs,Ne.symm h]
lemma VB (hf : MemLp f 2 circ) (n : ℕ) : B (V f) n = π*B f n/fr n := by
  rw [B,← (Vpair hf (siM n)).tsum_eq, tsum_eq_single n]
  · simp [crossTerm,A,B,int_ss,int_sc,mul_comm π]
  · intro m h
    simp [crossTerm,A,B,int_ss,int_sc,Ne.symm h]

end
end SN

/-! ## An L² derivative via weak compactness -/

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace


variable {a b : ℝ} {f : ℝ → ℝ}

lemma weak_seg {ι : Type*} {F : Filter ι} {v : ι → ℝ → ℝ}
    (h : WeakTo circ F v f) (ha : 0 ≤ a) (hb : b ≤ 2*π) :
    Tendsto (fun i => ∫ x, v i x ∂seg a b) F (𝓝 (∫ x, f x ∂seg a b)) := by
  have he : circ.restrict (Ioc a b) = seg a b := by
    rw [circ,seg,Measure.restrict_restrict measurableSet_Ioc, inter_eq_self_of_subset_left
      (Ioc_subset_Ioc ha hb)]
  simpa only [he] using weak_on h (measurableSet_Ioc (a := a) (b := b))

lemma Vder (hf : MemLp f 2 circ) :
    ∃ z : ℝ → ℝ, MemLp z 2 circ ∧
      ∀ a b, 0 ≤ a → a ≤ b → b ≤ 2*π → (∫ x, z x ∂seg a b) = V f a - V f b := by
  let v : ℕ → ℝ → ℝ := fun i => trig (Finset.range i) (fun n => -B f n) (A f)
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hx (i) : MemLp (v i) 2 circ := contLp (trigC _ _ _)
  have hb (i) : (∫ x, (v i x)^2 ∂circ) ≤ π * (π * ∫ x, f x ^2 ∂circ) := by
    unfold v; rw [trigSq]
    simp only [neg_sq, add_comm (B f _ ^2)]
    exact mul_le_mul_of_nonneg_left (bessel hf _) pi_pos.le
  obtain ⟨z,hz,_,ht⟩ := weak_limit U v hx hb
  refine ⟨z,hz,?_⟩
  intro a b ha hab hb'
  apply tendsto_nhds_unique (weak_seg ht ha hb')
  have he (i : ℕ) : (∫ x, v i x ∂seg a b) =
      (∑ n ∈ Finset.range i, VT f n a) - (∑ n ∈ Finset.range i, VT f n b) := by
    let w := fun x => ∑ n ∈ Finset.range i, -VT f n x
    have hd (x) : HasDerivAt w (v i x) x := by
      apply HasDerivAt.fun_sum
      intro n _
      have h := (((der_co n x).const_mul (A f n/fr n)).add
        ((der_si n x).const_mul (B f n/fr n))).neg
      convert h using 1
      · rfl
      have hne := (fr_pos n).ne'
      field_simp
      ring
    rw [segI hab, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((segInt hab).mp (int_two ((hx i).mono_measure (Measure.restrict_mono
        (Ioc_subset_Ioc ha hb') le_rfl))))]
    simp [w,Finset.sum_neg_distrib];ring
  simp_rw [he]
  exact ((Vsum hf a).tendsto_sum_nat.sub (Vsum hf b).tendsto_sum_nat).mono_left (Ultrafilter.of_le _)


lemma primitive_nn (hab : a ≤ b) (hf : Integrable f (seg a b))
    (h : ∀ l r, a ≤ l → l ≤ r → r ≤ b → 0 ≤ ∫ x, f x ∂seg l r) :
    0 ≤ᵐ[seg a b] f := by
  have hi := (segInt hab).mp hf
  have ht := hi.ae_hasDerivAt_integral
  rw [uIcc_of_le hab] at ht
  have hm : MonotoneOn (fun x => ∫ t in a..x, f t) (Icc a b) := by
    intro l hl r hr hlr
    have hi₁ : IntervalIntegrable f volume a l :=
      (segInt hl.1).mp (hf.mono_measure
        (Measure.restrict_mono (Ioc_subset_Ioc le_rfl hl.2) le_rfl))
    have hi₂ : IntervalIntegrable f volume l r :=
      (segInt hlr).mp (hf.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc hl.1 hr.2) le_rfl))
    have hn := h l r hl.1 hlr hr.2
    rw [segI hlr] at hn
    change (∫ t in a..l, f t) ≤ ∫ t in a..r, f t
    rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
    exact le_add_of_nonneg_right hn
  filter_upwards [ae_restrict_of_ae ht,in_seg] with x hx hxi
  have hd := hx (Ioo_subset_Icc_self hxi) a (left_mem_Icc.mpr hab)
  have hs := hm.derivWithin_nonneg (x := x)
  rwa [derivWithin_of_mem_nhds (Icc_mem_nhds hxi.1 hxi.2), hd.deriv] at hs

lemma primitive_eq {g : ℝ → ℝ} (hab : a ≤ b) (hf : Integrable f (seg a b))
    (hg : Integrable g (seg a b))
    (h : ∀ l r, a ≤ l → l ≤ r → r ≤ b → (∫ x, f x ∂seg l r) = ∫ x, g x ∂seg l r) :
    f =ᵐ[seg a b] g := by
  have ht := ((segInt hab).mp hf).ae_hasDerivAt_integral
  have hu := ((segInt hab).mp hg).ae_hasDerivAt_integral
  rw [uIcc_of_le hab] at ht hu
  filter_upwards [ae_restrict_of_ae ht,ae_restrict_of_ae hu,in_seg] with x hx hy hxi
  have hd := hx (Ioo_subset_Icc_self hxi) a (left_mem_Icc.mpr hab)
  have he := hy (Ioo_subset_Icc_self hxi) a (left_mem_Icc.mpr hab)
  apply hd.unique
  apply he.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hxi.1 hxi.2] with y hy'
  simpa only [segI hy'.1] using h a y le_rfl hy'.1 hy'.2

end
end SN

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace


lemma weak_ae {μ : Measure ℝ} [IsFiniteMeasure μ]
    {u : ℕ → ℝ → ℝ} {g f : ℝ → ℝ} {F : Filter ℕ} [F.NeBot] (hF : F ≤ atTop)
    (hu : ∀ i, Measurable (u i)) (hg : MemLp g 2 μ)
    (hf : Measurable f) (he : ∀ᵐ x ∂μ, Tendsto (fun i => u i x) atTop (𝓝 (f x)))
    (hw : WeakTo μ F u g) : g =ᵐ[μ] f := by
  let D : ℕ → Set ℝ := fun n => ⋂ i, {x | ‖u i x‖ ≤ (n:ℝ)}
  have hD (n) : MeasurableSet (D n) :=
    MeasurableSet.iInter fun i => measurableSet_le (hu i).norm measurable_const
  have hd (n : ℕ) (i) : ∀ᵐ x ∂μ.restrict (D n), ‖u i x‖ ≤ (n:ℝ) :=
    (ae_restrict_mem (hD n)).mono fun x hx => mem_iInter.mp hx i
  have hN (n) : g =ᵐ[μ.restrict (D n)] f := by
    have hi : Integrable f (μ.restrict (D n)) := by
      apply (integrable_const (n:ℝ)).mono' hf.aestronglyMeasurable
      filter_upwards [ae_restrict_of_ae he,ae_all_iff.mpr (hd n)] with x hx h
      exact le_of_tendsto hx.norm (Eventually.of_forall h)
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun _ _ _ => (int_two hg).integrableOn.integrableOn)
      (fun _ _ _ => hi.integrableOn) (fun s hs _ => ?_)
    rw [Measure.restrict_restrict hs]
    refine tendsto_nhds_unique (weak_on hw (hs.inter (hD n))) (Tendsto.mono_left ?_ hF)
    apply tendsto_integral_of_dominated_convergence (fun _ => (n:ℝ))
      (fun i => (hu i).aestronglyMeasurable) (integrable_const _)
      (fun i => ae_restrict_of_ae_restrict_of_subset inter_subset_right (hd n i))
      (ae_restrict_of_ae he)
  have hNN (n) : ∀ᵐ x ∂μ, x ∈ D n → g x = f x := (ae_restrict_iff' (hD n)).mp (hN n)
  filter_upwards [he, ae_all_iff.mpr hNN] with x hx hm
  obtain ⟨c,hc⟩ := hx.norm.bddAbove_range
  obtain ⟨n,hn⟩ := exists_nat_gt c
  exact hm n (mem_iInter.mpr fun i => (hc (mem_range_self i)).trans hn.le)

end
end SN

/-! ## The logarithmic kernel by Abel regularization -/

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace


def K (x : ℝ) := -log (2*|sin (x/2)|)
lemma Kmeas : Measurable K := by unfold K; fun_prop
lemma Kneg (x : ℝ) : K (-x) = K x := by simp [K,neg_div]
lemma Kper : Per K := by
  intro x
  rw [K,K,add_div,mul_div_cancel_left₀ _ two_ne_zero,sin_add_pi,abs_neg]
lemma Kposform {x : ℝ} (h : x ∈ Ioo 0 (2*π)) : K x = -log (2*sin (x/2)) := by
  rw [K,abs_of_pos (sin_pos_of_pos_of_lt_pi (by linarith [h.1]) (by linarith [h.2]))]

def Abel (r x : ℝ) := -log ‖1-(r:ℂ)*Complex.exp ((x:ℂ)*Complex.I)‖

lemma chord (x : ℝ) : ‖1-Complex.exp ((x:ℂ)*Complex.I)‖ = 2*|sin (x/2)| := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub]
  simp only [Complex.normSq_one, Complex.normSq_eq_norm_sq,Complex.norm_exp_ofReal_mul_I,one_mul,
    Complex.conj_re, Complex.exp_ofReal_mul_I_re, mul_pow, sq_abs,norm_one]
  have ht := cos_two_mul' (x/2)
  rw [mul_div_cancel₀ _ two_ne_zero] at ht
  nlinarith [sin_sq_add_cos_sq (x/2)]

lemma Abel_lim {x : ℝ} (hx : x ∈ Ioo 0 (2*π)) :
    Tendsto (fun r => Abel r x) (𝓝 1) (𝓝 (K x)) := by
  have h : ContinuousAt (fun r : ℝ => Abel r x) 1 := by
    unfold Abel
    apply ContinuousAt.neg
    apply ContinuousAt.log (by fun_prop)
    rw [Complex.ofReal_one,one_mul,chord]
    have ht := sin_pos_of_pos_of_lt_pi (x := x/2) (by linarith [hx.1]) (by linarith [hx.2])
    positivity
  simpa [ContinuousAt, Abel, K,chord] using h

def radial (r : ℝ) (n : ℕ) : ℝ := r^(n+1)/fr n

lemma radial_sum {r : ℝ} (h : r ∈ Ioo 0 1) :
    Summable (radial r) := by
  refine .of_nonneg_of_le (fun n => div_nonneg (pow_nonneg h.1.le _) (fr_pos n).le)
    (fun n => div_le_self (pow_nonneg h.1.le _) (fr_one n)) ?_
  exact (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one h.1.le h.2)

lemma Abel_sum {r : ℝ} (h : r ∈ Ioo 0 1) (x : ℝ) :
    HasSum (fun n => radial r n * co n x) (Abel r x) := by
  have hu : ‖(r:ℂ)*Complex.exp ((x:ℂ)*Complex.I)‖ < 1 := by
    rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h.1]
    exact h.2
  have ht := Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log' hu)
  rw [Complex.neg_re,Complex.log_re] at ht
  convert ht using 1
  funext n
  rw [mul_pow,← Complex.exp_nat_mul,← Complex.ofReal_pow,← mul_assoc,
    show ((n:ℂ)+1) = ((fr n:ℝ):ℂ) by simp [fr],
    show ((↑(n+1 : ℕ) : ℂ)*(x:ℂ)) = ((fr n*x:ℝ):ℂ) by simp [fr],
    Complex.div_ofReal_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re,zero_mul,sub_zero]
  unfold radial co;ring
  rfl


variable {r : ℝ}
lemma radial_le (h : r ∈ Ioo 0 1) (n : ℕ) : radial r n ≤ 1/fr n :=
  div_le_div_of_nonneg_right (pow_le_one₀ h.1.le h.2.le) (fr_pos n).le

lemma radial_pos (h : r ∈ Ioo 0 1) (n : ℕ) : 0 ≤ radial r n :=
  div_nonneg (pow_nonneg h.1.le _) (fr_pos n).le

lemma Abel_bound (h : r ∈ Ioo 0 1) (n : ℕ) (x : ℝ) :
    ‖radial r n * co n x‖ ≤ radial r n := by
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (radial_pos h _)]
  exact mul_le_of_le_one_right (radial_pos h n) (co_abs _ _)

lemma Abel_c (h : r ∈ Ioo 0 1) : Continuous (Abel r) := by
  have he : Abel r = fun x => ∑' n, radial r n * co n x :=
    funext fun x => (Abel_sum h x).tsum_eq.symm
  exact he ▸ continuous_tsum (f := fun n x => radial r n * co n x)
    (fun n => continuous_const.mul (coC _)) (radial_sum h) (Abel_bound h)

lemma Abel_pair (h : r ∈ Ioo 0 1) {f : ℝ → ℝ} (hf : MemLp f 2 circ) :
    HasSum (fun n => radial r n * A f n) (∫ x, Abel r x*f x ∂circ) := by
  have he := int_series (u := fun n x => radial r n * co n x)
    (fun n => continuous_const.mul (coC _)) (radial_sum h) (Abel_bound h)
    (Abel_sum h) (int_two hf)
  simpa only [mul_assoc,integral_const_mul,mul_comm (co _ _) (f _),A] using he

lemma Abel_a (h : r ∈ Ioo 0 1) (n : ℕ) : A (Abel r) n = radial r n * π := by
  rw [A,← (Abel_pair h (coM n)).tsum_eq,tsum_eq_single n]
  · simp [A,int_cc]
  · intro m he; simp [A,int_cc,Ne.symm he]

lemma Abel_L2 (h : r ∈ Ioo 0 1) :
    (∫ x, Abel r x ^ 2 ∂circ) ≤ (∑' n, 1 / fr n ^2) * π := by
  simp_rw [sq (Abel r _)]
  have he := Abel_pair h (contLp (Abel_c h))
  rw [← he.tsum_eq,← tsum_mul_right]
  apply he.summable.tsum_le_tsum _ (fr_inv_sq.mul_right π)
  intro n
  rw [Abel_a h,← mul_assoc,← sq]
  have h0 := (sq_le_sq₀ (radial_pos h n)
    (div_nonneg zero_le_one (fr_pos n).le)).mpr (radial_le h n)
  rw [div_pow,one_pow] at h0
  exact mul_le_mul_of_nonneg_right h0 pi_pos.le

def rs (i : ℕ) : ℝ := 1-1/(i+2:ℝ)
lemma rs_mem (i : ℕ) : rs i ∈ Ioo 0 1 := by
  have h : 1 < (i:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) i]
  exact ⟨sub_pos.mpr ((div_lt_one (by linarith)).mpr h), sub_lt_self _ (by positivity)⟩

lemma rs_lim : Tendsto rs atTop (𝓝 1) := by
  have h : Tendsto (fun i : ℕ => 1/((i:ℝ)+2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  unfold rs; simpa using (h.const_sub 1)


lemma weak_K :
    MemLp K 2 circ ∧ WeakTo circ (Ultrafilter.of (atTop : Filter ℕ)) (fun i => Abel (rs i)) K := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨z,hz,_,hw⟩ := weak_limit U (fun i => Abel (rs i))
    (fun i => contLp (Abel_c (rs_mem i))) (fun i => Abel_L2 (rs_mem i))
  have he : z =ᵐ[circ] K := weak_ae (Ultrafilter.of_le atTop)
    (fun i => (Abel_c (rs_mem i)).measurable) hz Kmeas
    (in_seg.mono fun x hx => (Abel_lim hx).comp rs_lim) hw
  refine ⟨hz.ae_eq he,fun g hg => ?_⟩
  rw [← integral_congr_ae (show (fun x => z x*g x) =ᵐ[circ] (fun x => K x*g x)
    from he.mono fun x hx => congrArg (· * g x) hx)]
  exact hw g hg

lemma KL : MemLp K 2 circ := weak_K.1

lemma Kpair {f : ℝ → ℝ} (hf : MemLp f 2 circ) :
    (∫ x, K x*f x ∂circ) = ∑' n, A f n / fr n := by
  refine tendsto_nhds_unique (weak_K.2 f hf) (Tendsto.mono_left ?_ (Ultrafilter.of_le _))
  simp_rw [← (Abel_pair (rs_mem _) hf).tsum_eq]
  apply tendsto_tsum_of_dominated_convergence (sum_abs_div (sum_A hf))
  · intro n
    have ht := ((rs_lim.pow (n+1)).div_const (fr n)).mul_const (A f n)
    simp only [one_pow,one_div,inv_mul_eq_div] at ht
    exact ht
  refine Eventually.of_forall fun i n => ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (radial_pos (rs_mem i) n)]
  apply (mul_le_mul_of_nonneg_right (radial_le (rs_mem i) n) (abs_nonneg _)).trans_eq
  ring

lemma Kmean : (∫ x, K x ∂circ) = 0 := by
  simpa [A,int_co] using Kpair (memLp_const 1)

end
end SN

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace


variable {f g : ℝ → ℝ}
lemma A_sub (hp : Per f) (hf : MemLp f 2 circ) (c : ℝ) (n : ℕ) :
    A (fun x => f (c-x)) n = A f n * co n c + B f n * si n c := by
  rw [A,← circ_sub (f := fun x => f (c-x)*co n x) ((per_sub hp c).mul (coP n)) c]
  simp_rw [sub_sub_cancel,co_sub,mul_add,mul_comm (co n c),mul_comm (si n c),
    ← mul_assoc]
  rw [integral_add ((intPair hf (coM _)).mul_const _) ((intPair hf (siM _)).mul_const _),
    integral_mul_const,integral_mul_const];rfl

lemma B_sub (hp : Per f) (hf : MemLp f 2 circ) (c : ℝ) (n : ℕ) :
    B (fun x => f (c-x)) n = A f n * si n c - B f n * co n c := by
  rw [B,← circ_sub (f := fun x => f (c-x)*si n x) ((per_sub hp c).mul (siP n)) c]
  simp_rw [sub_sub_cancel,si_sub,mul_sub,mul_comm (co n c),mul_comm (si n c),
    ← mul_assoc]
  rw [integral_sub ((intPair hf (coM _)).mul_const _) ((intPair hf (siM _)).mul_const _),
    integral_mul_const,integral_mul_const];rfl

lemma A_add (hp : Per f) (hf : MemLp f 2 circ) (c : ℝ) (n : ℕ) :
    A (fun x => f (c+x)) n = A f n * co n c + B f n * si n c := by
  rw [A,← circ_sub (f := fun x => f (c+x)*co n x) ((per_add hp c).mul (coP n)) 0]
  simp only [zero_sub,co_neg,← sub_eq_add_neg]
  exact A_sub hp hf _ _

lemma B_add (hp : Per f) (hf : MemLp f 2 circ) (c : ℝ) (n : ℕ) :
    B (fun x => f (c+x)) n = B f n * co n c - A f n * si n c := by
  rw [B,← circ_sub (f := fun x => f (c+x)*si n x) ((per_add hp c).mul (siP n)) 0]
  simp only [zero_sub,si_neg,← sub_eq_add_neg,mul_neg,integral_neg]
  rw [← neg_sub]
  exact congrArg Neg.neg (B_sub hp hf _ _)

lemma Q_add (hp : Per f) (hf : MemLp f 2 circ) (c : ℝ) :
    Q (fun x => f (c+x)) = Q f := by
  apply tsum_congr;intro n
  rw [qt,pw,A_add hp hf,B_add hp hf,qt,pw]
  have he := co_si n c
  calc
    _ = ((A f n)^2+(B f n)^2)*(co n c^2+si n c^2) / fr n := by ring
    _ = _ := by rw [he,mul_one]

lemma V_ae (h : f =ᵐ[circ] g) : V f = V g := by
  have he (u : ℝ → ℝ) : (∫ x, f x * u x ∂circ) = ∫ x, g x * u x ∂circ :=
    integral_congr_ae (h.mono fun x hx => congrArg (· * u x) hx)
  funext x
  simp only [V,VT,A,B,he]

lemma V_kernel (hp : Per f) (hf : MemLp f 2 circ) (c : ℝ) :
    V f c = ∫ x, K (c-x)*f x ∂circ := by
  rw [← circ_sub (f := fun x => K (c-x)*f x) ((per_sub Kper c).mul hp) c]
  simp only [sub_sub_cancel]
  rw [Kpair (minusLp hp hf c)]
  apply tsum_congr; intro n
  rw [A_sub hp hf,VT];ring

lemma V_add (hp : Per f) (hf : MemLp f 2 circ) (c x : ℝ) :
    V (fun y => f (c+y)) x = V f (c+x) := by
  rw [V_kernel (per_add hp c) (plusLp hp hf _),V_kernel hp hf,
    ← circ_add (f := fun y => K (c+x-y)*f y) ((per_sub Kper _).mul hp) c]
  simp only [add_sub_add_left_eq_sub]

lemma V_sub (hp : Per f) (hf : MemLp f 2 circ) (c x : ℝ) :
    V (fun y => f (c-y)) x = V f (c-x) := by
  rw [V_kernel (per_sub hp c) (minusLp hp hf _),V_kernel hp hf,
    ← circ_sub (f := fun y => K (c-x-y)*f y) ((per_sub Kper _).mul hp) c]
  exact integral_congr_ae (Eventually.of_forall fun y => by
    simp only [show c-x-(c-y) = -(x-y) by ring,Kneg])

end
end SN

/-! ## Relaxation of support and normalization -/

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace


structure Bd (f : ℝ → ℝ) : Prop where
  meas : AEStronglyMeasurable f circ
  bound : ∃ M, ∀ᵐ x ∂circ, |f x| ≤ M

structure Box (w : ℝ → ℝ) : Prop where
  meas : AEStronglyMeasurable w circ
  lo : ∀ᵐ x ∂circ, 0 ≤ w x
  hi : ∀ᵐ x ∂circ, w x ≤ 1

variable {f g w v : ℝ → ℝ}

lemma Bd.lp (hf : Bd f) : MemLp f 2 circ := by
  obtain ⟨M,hM⟩ := hf.bound
  exact MemLp.of_bound hf.meas M (by simpa [Real.norm_eq_abs] using hM)
lemma Bd.int (hf : Bd f) : Integrable f circ := int_two hf.lp
lemma Bd.ofC (hf : Continuous f) : Bd f :=
  ⟨hf.aestronglyMeasurable,contBound hf.continuousOn⟩
lemma Bd.const (c : ℝ) : Bd (fun _ => c) := .ofC continuous_const
lemma Bd.ind {s : Set ℝ} (hs : MeasurableSet s) : Bd (s.indicator (fun _ => 1)) :=
  ⟨(aestronglyMeasurable_const).indicator hs, 1, Eventually.of_forall (fun x => by
    by_cases hx : x ∈ s <;> simp [hx])⟩
lemma Bd.add (hf : Bd f) (hg : Bd g) : Bd (fun x => f x+g x) := by
  obtain ⟨M,hM⟩ := hf.bound
  obtain ⟨N,hN⟩ := hg.bound
  refine ⟨hf.meas.add hg.meas, M+N, ?_⟩
  filter_upwards [hM,hN] with x hx hy
  exact (abs_add_le _ _).trans (add_le_add hx hy)
lemma Bd.sub (hf : Bd f) (hg : Bd g) : Bd (fun x => f x-g x) := by
  obtain ⟨M,hM⟩ := hf.bound
  obtain ⟨N,hN⟩ := hg.bound
  refine ⟨hf.meas.sub hg.meas, M+N, ?_⟩
  filter_upwards [hM,hN] with x hx hy
  exact (abs_sub _ _).trans (add_le_add hx hy)
lemma Bd.mul (hf : Bd f) (hg : Bd g) : Bd (fun x => f x*g x) := by
  obtain ⟨M,hM⟩ := hf.bound
  obtain ⟨N,hN⟩ := hg.bound
  refine ⟨hf.meas.mul hg.meas, M*N, ?_⟩
  filter_upwards [hM,hN] with x hx hy
  rw [abs_mul];exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
lemma Bd.sq (hf : Bd f) : Bd (fun x => f x^2) := by
  simp_rw [pow_two];exact hf.mul hf
lemma Bd.smul (hf : Bd f) (t : ℝ) : Bd (fun x => t*f x) := (Bd.const t).mul hf
lemma Bd.div (hf : Bd f) (t : ℝ) : Bd (fun x => f x/t) := by
  simp_rw [div_eq_mul_inv];exact hf.mul (Bd.const _)
lemma Bd.ae (hf : Bd f) (h : f =ᵐ[circ] g) : Bd g := by
  obtain ⟨M,hM⟩ := hf.bound
  exact ⟨hf.meas.congr h, M, (h.and hM).mono fun x hx => by rw [← hx.1];exact hx.2⟩
lemma Bd.pair (hf : Bd f) (hg : MemLp g 2 circ) :
    Integrable (fun x => g x * f x) circ := intPair hg hf.lp
lemma Bd.mulLp (hf : Bd f) (hg : MemLp g 2 circ) : MemLp (fun x => g x*f x) 2 circ :=
  let ⟨_,h⟩ := hf.bound; mul_bdd hg hf.meas h

lemma Box.bd (h : Box w) : Bd w :=
  ⟨h.meas,1,(h.lo.and h.hi).mono fun x hx => by rw [abs_of_nonneg hx.1]; exact hx.2⟩
lemma Box.lp (h : Box w) : MemLp w 2 circ := h.bd.lp
lemma Box.int (h : Box w) : Integrable w circ := h.bd.int

def mass (w : ℝ → ℝ) := ∫ x, w x ∂circ
lemma Box.nn (h : Box w) : 0 ≤ mass w := integral_nonneg_of_ae h.lo
lemma Box.le (h : Box w) : mass w ≤ 2*π := by
  calc
    _ ≤ ∫ _x, (1:ℝ) ∂circ := integral_mono_ae h.int (integrable_const _) h.hi
    _ = _ := by rw [segOne tau.le];ring
lemma Box.sq_le (h : Box w) : (∫ x, w x ^ 2 ∂circ) ≤ mass w := by
  apply integral_mono_ae h.lp.integrable_sq h.int
  filter_upwards [h.lo,h.hi] with x hx hy
  exact pow_le_of_le_one hx hy (by decide)
lemma Box.conv (hw : Box w) (hv : Box v) {t : ℝ} (ht : t ∈ Icc 0 1) :
    Box (fun x => (1-t)*w x+t*v x) := by
  refine ⟨((hw.bd.smul _).add (hv.bd.smul _)).meas, ?_, ?_⟩
  · filter_upwards [hw.lo,hv.lo] with x hx hy
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hx) (mul_nonneg ht.1 hy)
  · filter_upwards [hw.hi,hv.hi] with x hx hy
    exact (add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left hy ht.1)).trans_eq (by ring)

lemma box_ind {s : Set ℝ} (hs : MeasurableSet s) : Box (s.indicator (fun _ => 1)) := by
  refine ⟨(Bd.ind hs).meas,Eventually.of_forall ?_,Eventually.of_forall ?_⟩ <;>
    intro x <;> by_cases hx : x ∈ s <;> simp [hx]

end
end SN

/-! ## The weighted variance test -/

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace


structure Feas (w f : ℝ → ℝ) : Prop where
  box : Box w
  lp : MemLp f 2 circ
  bound : (∫ x, f x^2 ∂circ) ≤ 1
  mean : (∫ x, f x ∂circ) = 0
  test : ∀ g : ℝ → ℝ, Bd g →
    2*(∫ x, f x*g x ∂circ) ≤ 1 + ∫ x, w x*g x^2 ∂circ

variable {w f v g : ℝ → ℝ} {d c : ℝ}

lemma makeFeas (hw : Box w) (hf : MemLp f 2 circ) (hm : (∫ x, f x ∂circ) = 0)
    {j : ℝ → ℝ} (hj : Integrable j circ) (hn : ∀ᵐ x ∂circ, 0 ≤ j x)
    (hb : (∫ x, j x ∂circ) ≤ 1) (hu : ∀ᵐ x ∂circ, f x^2 ≤ w x*j x) :
    Feas w f := by
  refine ⟨hw,hf,?_,hm,?_⟩
  · apply le_trans _ hb
    apply integral_mono_ae hf.integrable_sq hj
    filter_upwards [hu,hw.hi,hn] with x hx hh hx'
    exact hx.trans (mul_le_of_le_one_left hx' hh)
  intro g hg
  apply le_trans _ (add_le_add_left hb _)
  rw [← integral_const_mul,← integral_add hj (hw.bd.mul hg.sq).int]
  apply integral_mono_ae ((hg.pair hf).const_mul _) (hj.add (hw.bd.mul hg.sq).int)
  filter_upwards [hu,hw.lo,hn] with x hx hh hx'
  simp only [Pi.add_apply]
  by_cases hl : 0 < w x
  · apply le_of_mul_le_mul_left _ hl
    nlinarith [sq_nonneg (f x-w x*g x)]
  · have hz : w x = 0 := le_antisymm (le_of_not_gt hl) hh
    rw [hz,zero_mul] at hx
    have he : f x = 0 := by nlinarith
    simp [he,hz,hx']

lemma zeroFeas (h : Box w) : Feas w (fun _ => 0) := by
  refine makeFeas h (memLp_const _) (by simp) (integrable_const (0:ℝ))
    (Eventually.of_forall fun _ => le_rfl) (by simp) ?_
  simp

lemma box_const {c : ℝ} (hc : c ∈ Icc 0 1) : Box (fun _ => c) :=
  ⟨aestronglyMeasurable_const,Eventually.of_forall (fun _ => hc.1),Eventually.of_forall fun _ => hc.2⟩
lemma box_zero : Box (fun _ => 0) := box_const ⟨le_rfl,zero_le_one⟩
lemma box_one : Box (fun _ => 1) := box_const ⟨zero_le_one,le_rfl⟩
lemma Q_zero : Q (fun _ => 0) = 0 := by simp [Q,qt,pw,A,B]
lemma Feas.le (h : Feas w f) : Q f ≤ π :=
  (Qle h.lp).trans (mul_le_of_le_one_right pi_pos.le h.bound)

lemma limitFeas {ι : Type*} (U : Ultrafilter ι) (w f : ι → ℝ → ℝ) (h : ∀ i, Feas (w i) (f i)) :
    ∃ v g : ℝ → ℝ, Feas v g ∧ WeakTo circ U w v ∧ WeakTo circ U f g := by
  obtain ⟨v,hv,_,hw⟩ := weak_limit U w (fun i => (h i).box.lp)
    (fun i => (h i).box.sq_le.trans (h i).box.le)
  obtain ⟨g,hg,hb,hf⟩ := weak_limit U f (fun i => (h i).lp) (fun i => (h i).bound)
  refine ⟨v,g,⟨⟨hv.aestronglyMeasurable,?_,?_⟩,hg,hb,?_,?_⟩,hw,hf⟩
  · exact weak_le (fun _ => memLp_const (0:ℝ)) (fun i => (h i).box.lp)
      (memLp_const _) hv weak_id hw fun i => (h i).box.lo
  · exact weak_le (fun i => (h i).box.lp) (fun _ => memLp_const (1:ℝ))
      hv (memLp_const _) hw weak_id fun i => (h i).box.hi
  · apply tendsto_nhds_unique (weak_const hf)
    simp_rw [fun i => (h i).mean]
    exact tendsto_const_nhds
  · intro u hu
    exact le_of_tendsto_of_tendsto ((hf u hu.lp).const_mul 2)
      ((hw _ hu.sq.lp).const_add 1) (Eventually.of_forall fun i => (h i).test u hu)

def Best (d c : ℝ) : Prop :=
  ∀ w f : ℝ → ℝ, Feas w f → Q f ≤ c + d * mass w
structure Win (d c : ℝ) (w f : ℝ → ℝ) : Prop where
  best : Best d c
  feas : Feas w f
  eq : Q f = c + d * mass w


lemma best_nn (h : Best d c) : 0 ≤ c := by
  simpa [mass,Q_zero] using h _ _ (zeroFeas box_zero)

lemma exists_win {d : ℝ} (hd : 0 ≤ d) :
    ∃ c : ℝ, ∃ w f : ℝ → ℝ, Win d c w f := by
  let S : Set ℝ := {y | ∃ w f, Feas w f ∧ y = Q f - d*mass w}
  have hn : S.Nonempty := ⟨_,_,_,zeroFeas box_zero,rfl⟩
  have hb : BddAbove S := by
    refine ⟨π,?_⟩
    rintro y ⟨w,f,h,rfl⟩
    exact (sub_le_self _ (mul_nonneg hd h.box.nn)).trans h.le
  obtain ⟨u,_,hu,hs⟩ := exists_seq_tendsto_sSup hn hb
  change ∀ i, ∃ w f, Feas w f ∧ u i = Q f-d*mass w at hs
  choose w f h he using hs
  let U := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨v,g,hv,ht,ht'⟩ := limitFeas U w f h
  refine ⟨sSup S,v,g,?_,hv,?_⟩
  · intro y z hz
    exact sub_le_iff_le_add.mp (le_csSup hb (show Q z - d * mass y ∈ S from ⟨_,_,hz,rfl⟩))
  · apply sub_eq_iff_eq_add.mp
    apply tendsto_nhds_unique _ (hu.mono_left (Ultrafilter.of_le atTop))
    rw [show u = _ from funext he]
    exact (weak_Q (fun i => (h i).lp) hv.lp (fun i => (h i).bound) ht').sub
      ((weak_const ht).const_mul _)

lemma win_limit {ι : Type*} (U : Ultrafilter ι) {a b : ι → ℝ} {d : ℝ}
    {w f : ι → ℝ → ℝ} (h : ∀ i, Win (a i) (b i) (w i) (f i))
    (hd : Tendsto a U (𝓝 d)) :
    ∃ c v g, Win d c v g ∧ Tendsto (fun i => mass (w i)) U (𝓝 (mass v)) := by
  obtain ⟨v,g,hg,hv,ht⟩ := limitFeas U w f fun i => (h i).feas
  have hm := weak_const hv
  have hl := (weak_Q (fun i => (h i).feas.lp) hg.lp (fun i => (h i).feas.bound) ht).sub (hd.mul hm)
  refine ⟨Q g-d*mass v,v,g,⟨?_,hg,by ring⟩,hm⟩
  intro y z hz
  apply ge_of_tendsto (hl.add (hd.mul_const (mass y)))
  refine Eventually.of_forall (fun i => ?_)
  change Q z ≤ Q (f i) - a i * mass (w i) + a i * mass y
  rw [(h i).eq,add_sub_cancel_right]
  exact (h i).best _ _ hz


lemma Best.cost (h : Best d c) (hw : Box w)
    (hf : MemLp f 2 circ) (hm : (∫ x, f x ∂circ) = 0)
    {j : ℝ → ℝ} (hj : Integrable j circ) (hn : ∀ᵐ x ∂circ, 0 ≤ j x)
    (hu : ∀ᵐ x ∂circ, f x^2 ≤ w x*j x) :
    Q f ≤ (c + d*mass w) * (∫ x, j x ∂circ) := by
  let t := ∫ x, j x ∂circ
  have ht : 0 ≤ t := integral_nonneg_of_ae hn
  rcases ht.eq_or_lt with ht | ht
  · have hh : (∫ x, f x^2 ∂circ) ≤ t := by
      apply integral_mono_ae hf.integrable_sq hj
      filter_upwards [hu,hw.hi,hn] with x hx hh hx'
      exact hx.trans (mul_le_of_le_one_left hx' hh)
    change Q f ≤ _ * t
    apply (Qle hf).trans
    apply (mul_le_mul_of_nonneg_left hh pi_pos.le).trans
    rw [← ht,mul_zero,mul_zero]
  let r := (√t)⁻¹
  have hr : r^2*t = 1 := by rw [show r = _ from rfl,inv_pow,sq_sqrt ht.le,inv_mul_cancel₀ ht.ne']
  have hh : Feas w (fun x => r*f x) := by
    refine makeFeas hw (hf.const_mul _) (by rw [integral_const_mul,hm,mul_zero])
      (hj.const_mul (r^2)) ?_ ?_ ?_
    · exact hn.mono fun _ h' => mul_nonneg (sq_nonneg _) h'
    · rw [integral_const_mul];exact hr.le
    · filter_upwards [hu] with x hx
      rw [mul_pow,mul_left_comm]
      exact mul_le_mul_of_nonneg_left hx (sq_nonneg _)
  have hv := h _ _ hh
  rw [Q_scale] at hv
  have he := mul_le_mul_of_nonneg_right hv ht.le
  rw [mul_right_comm,hr,one_mul] at he
  exact he

lemma Best.supp (h : Best d c) (hw : Box w)
    (hf : MemLp f 2 circ) (hm : (∫ x, f x ∂circ) = 0)
    (hu : ∀ᵐ x ∂circ, f x = 0 ∨ w x = 1) :
    Q f ≤ (c + d*mass w) * (∫ x, f x ^ 2 ∂circ) := by
  refine h.cost hw hf hm hf.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _) ?_
  filter_upwards [hu] with x hx
  rcases hx with hx|hx <;> simp [hx]

lemma Win.qpos (h : Win d c w f) (hc : 0 < c) (hd : 0 ≤ d) : 0 < Q f :=
  h.eq.symm ▸ add_pos_of_pos_of_nonneg hc (mul_nonneg hd h.feas.box.nn)

end
end SN

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace


variable {f u w g v : ℝ → ℝ} {d c t L : ℝ}

def mu (w u : ℝ → ℝ) := ∫ x, w x*u x ∂circ
def m2 (w u : ℝ → ℝ) := ∫ x, w x*u x^2 ∂circ
def center (w u : ℝ → ℝ) := mu w u / mass w
def dev (w u : ℝ → ℝ) (x : ℝ) := u x - center w u
def var (w u : ℝ → ℝ) := m2 w (dev w u)

lemma center_eq (hw : Box w) (hu : Bd u) :
    mass w * center w u = mu w u := by
  rcases hw.nn.eq_or_lt with h|h
  · have he := (integral_eq_zero_iff_of_nonneg_ae hw.lo hw.int).mp h.symm
    have hz : mu w u = 0 := by
      unfold mu; apply integral_eq_zero_of_ae
      filter_upwards [he] with x hx
      simp [hx]
    rw [← h,zero_mul,hz]
  rw [center,mul_div_cancel₀ _ h.ne']

lemma mu_add (hw : Bd w) (hu : Bd u) (hv : Bd v) :
    mu w (fun x => u x + v x) = mu w u + mu w v := by
  unfold mu; simp_rw [mul_add]; rw [integral_add (hw.mul hu).int (hw.mul hv).int]
lemma mu_sub (hw : Bd w) (hu : Bd u) (hv : Bd v) :
    mu w (fun x => u x - v x) = mu w u - mu w v := by
  unfold mu; simp_rw [mul_sub]; rw [integral_sub (hw.mul hu).int (hw.mul hv).int]
lemma mu_const (w : ℝ → ℝ) (c : ℝ) : mu w (fun _ => c) = mass w*c := integral_mul_const _ _
lemma mu_scale (w u : ℝ → ℝ) (c : ℝ) : mu w (fun x => u x/c) = mu w u / c := by
  unfold mu; simp_rw [← mul_div_assoc];rw [integral_div]
lemma mu_dev (hw : Box w) (hu : Bd u) : mu w (dev w u) = 0 := by
  unfold dev;rw [mu_sub hw.bd hu (Bd.const _),mu_const,center_eq hw hu,sub_self]

lemma m2_nn (hw : Box w) (u : ℝ → ℝ) : 0 ≤ m2 w u :=
  integral_nonneg_of_ae (hw.lo.mono fun _ hx => mul_nonneg hx (sq_nonneg _))

lemma mu_mixed (hw : Bd w) (hu : Bd u) (hv : Bd v)
    (hm : mu w v = 0) (t : ℝ) :
    (∫ x, (u x-t)*(w x*v x) ∂circ) = ∫ x, u x*(w x*v x) ∂circ := by
  simp_rw [sub_mul]
  rw [integral_sub (hu.mul (hw.mul hv)).int ((hw.mul hv).int.const_mul _),integral_const_mul]
  unfold mu at hm;rw [hm,mul_zero,sub_zero]

lemma dev_pair (hw : Box w) (hu : Bd u) :
    (∫ x, u x*(w x*dev w u x) ∂circ) = var w u := by
  rw [← mu_mixed (v := dev w u) hw.bd hu (hu.sub (Bd.const _)) (mu_dev hw hu) (center w u)]
  unfold var m2 dev
  exact integral_congr_ae (Eventually.of_forall fun _ => by dsimp only;ring)

lemma var_eq (hw : Box w) (hu : Bd u) :
    var w u = m2 w u - center w u * mu w u := by
  rw [← dev_pair hw hu]
  have he (x) : u x * (w x * dev w u x) =
      w x * u x^2 - center w u * (w x * u x) := by unfold dev;ring
  simp_rw [he]
  rw [integral_sub (hw.bd.mul hu.sq).int ((hw.bd.mul hu).int.const_mul _), integral_const_mul]; rfl

lemma var_scale (hw : Box w) (hu : Bd u) (t : ℝ) :
    var w (fun x => u x/t) = var w u / t^2 := by
  have he (x) : dev w (fun x => u x/t) x = dev w u x /t := by
    unfold dev center
    rw [mu_scale];ring
  unfold var m2
  simp_rw [he,div_pow,← mul_div_assoc]
  rw [integral_div]


def FieldEq (f u : ℝ → ℝ) (L a : ℝ) : Prop :=
  ∀ x, V f x = L * u x + a

lemma Best.var_bound {a : ℝ} (h : Best d c) (hd : 0 ≤ d)
    (hf : MemLp f 2 circ) (hq : 0 < Q f)
    (hu : Bd u) (he : FieldEq f u (Q f) a) (hw : Box w) :
    Q f * var w u ≤ c + d * mass w := by
  let z := dev w u
  have hz : Bd z := hu.sub (Bd.const _)
  have hv : Bd (fun x => w x*z x) := hw.bd.mul hz
  have hj : Bd (fun x => w x*z x^2) := hw.bd.mul hz.sq
  have hqz : Q (fun x => w x*z x) ≤ (c+d*mass w)*var w u :=
    h.cost hw hv.lp (mu_dev hw hu) hj.int
      (hw.lo.mono fun x hx => mul_nonneg hx (sq_nonneg _))
      (Eventually.of_forall fun x => by rw [mul_pow,sq (w x),mul_assoc])
  have hvcs := (Vcs hf hv.lp).trans (mul_le_mul_of_nonneg_left hqz hq.le)
  have hid : (∫ x, V f x * (w x*z x) ∂circ) = Q f * var w u := by
    unfold FieldEq at he
    simp_rw [he,add_mul,mul_assoc (Q f)]
    rw [integral_add ((hu.mul hv).int.const_mul _) (hv.int.const_mul _),
        integral_const_mul,integral_const_mul,dev_pair hw hu]
    change _ + a*mu w (dev w u) = _
    rw [mu_dev hw hu,mul_zero,add_zero]
  rw [hid] at hvcs
  rcases (m2_nn hw z).eq_or_lt with h0|h0
  · rw [show var w u = 0 from h0.symm,mul_zero]
    exact add_nonneg (best_nn h) (mul_nonneg hd hw.nn)
  · apply le_of_mul_le_mul_left _ (mul_pos hq h0)
    change Q f*var w u * _ ≤ Q f*var w u * _
    nlinarith only [hvcs]

lemma Feas.tight (h : Feas w f) (hu : Bd u) (he : mu f u = 1)
    (h₂ : m2 w u = 1) : f =ᵐ[circ] fun x => w x*u x := by
  have hw := h.box.bd
  apply pair_ext (int_two h.lp) (hw.mul hu).int
  intro s hs
  let g := s.indicator (fun _ => (1:ℝ))
  have hg : Bd g := Bd.ind hs
  have hquad : (mu f g - mu (fun x => w x*u x) g)^2 ≤ m2 w g * 0 := by
    apply quad_cs
    intro t
    have ht := h.test _ (hu.sub (hg.smul t))
    have h1 (x) : f x*(u x-t*g x) = f x*u x-t*(f x*g x) := by ring
    have h3 (x) : w x*(u x-t*g x)^2 =
        w x*u x^2 - (2*t)*(w x*u x*g x) + t^2*(w x*g x^2) := by ring
    simp_rw [h1,h3] at ht
    rw [integral_sub (hu.pair h.lp) ((hg.pair h.lp).const_mul _),
        integral_add ((hw.mul hu.sq).sub (((hw.mul hu).mul hg).smul _)).int
          ((hw.mul hg.sq).int.const_mul _),
        integral_sub (hw.mul hu.sq).int (((hw.mul hu).mul hg).int.const_mul _),
        integral_const_mul,integral_const_mul,integral_const_mul] at ht
    unfold m2 at h₂ ⊢
    unfold mu at he ⊢
    nlinarith only [ht,he,h₂]
  change mu f g = mu (fun x => w x*u x) g
  nlinarith only [hquad]


structure Fit (w f u : ℝ → ℝ) (a : ℝ) : Prop where
  cont : Continuous u
  per : Per u
  eq : FieldEq f u (Q f) a
  ch : f =ᵐ[circ] fun x => w x*u x
  norm : m2 w u = 1
  mean : mu w u = 0

lemma fit_win (h : Win d c w f) (hd : 0 ≤ d) (hq : 0 < Q f) :
    ∃ u a, Fit w f u a := by
  let a := center w (V f)
  let u := fun x => (V f x - a)/Q f
  have hf := h.feas.lp
  have hw := h.feas.box
  have hc : Continuous u := ((Vc hf).sub continuous_const).div_const _
  have hu := Bd.ofC hc
  have he : FieldEq f u (Q f) a := by
    intro x;dsimp [u];rw [mul_div_cancel₀ _ hq.ne',sub_add_cancel]
  have hm : mu w u = 0 := by
    change mu w (fun x => dev w (V f) x / Q f) = 0
    rw [mu_scale,mu_dev hw (Bd.ofC (Vc hf)),zero_div]
  have hi : mu f u = 1 := by
    unfold u
    rw [mu_scale,mu]
    simp_rw [mul_sub,mul_comm (f _) (V f _)]
    rw [integral_sub (intPair (VM hf) hf) ((int_two hf).mul_const _),
      integral_mul_const,h.feas.mean,Vself hf,zero_mul,sub_zero,div_self hq.ne']
  have hn : m2 w u = 1 := by
    have ht := h.feas.test u hu
    change 2*mu f u ≤ 1+m2 w u at ht
    have hb := h.best.var_bound hd hf hq hu he hw
    rw [var_eq hw hu,hm,mul_zero,sub_zero,← h.eq] at hb
    nlinarith only [hi,ht,hb,hq]
  exact ⟨u,a,hc,fun x => by dsimp [u];rw [Vp f],he,h.feas.tight hu hi hn,hn,hm⟩

lemma Fit.mass_pos {a : ℝ} (hu : Fit w f u a) (hw : Box w) : 0 < mass w := by
  rcases hw.nn.eq_or_lt with h | h
  · have he := (integral_eq_zero_iff_of_nonneg_ae hw.lo hw.int).mp h.symm
    have hz : m2 w u = 0 := integral_eq_zero_of_ae (he.mono fun x hx => by simp [hx])
    linarith [hu.norm]
  exact h

end
end SN

/-! ## Optimal charges and the threshold rule -/

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace


variable {f u w v : ℝ → ℝ} {d c t a : ℝ}

lemma mu_mix (hw : Box w) (hv : Box v) (hu : Bd u) (t : ℝ) :
    mu (fun x => (1-t)*w x+t*v x) u = (1-t)*mu w u+t*mu v u := by
  unfold mu
  simp_rw [add_mul,mul_assoc]
  rw [integral_add ((hw.bd.mul hu).int.const_mul _) ((hv.bd.mul hu).int.const_mul _),
      integral_const_mul,integral_const_mul]

lemma mass_mix (hw : Box w) (hv : Box v) (t : ℝ) :
    mass (fun x => (1-t)*w x+t*v x) = (1-t)*mass w+t*mass v := by
  simpa [mu,mass] using mu_mix hw hv (Bd.const 1) t

lemma win_direction (h : Win d c w f) (hd : 0 ≤ d) (hq : 0 < Q f)
    (fit : Fit w f u a) (hv : Box v) :
    Q f * m2 v u ≤ c + d*mass v := by
  have hw := h.feas.box
  have hu := Bd.ofC fit.cont
  have hm := fit.mass_pos hw
  have hi (t : ℝ) (ht : t ∈ Ioo 0 1) :
      ((1-t)*mass w+t*mass v) * (Q f*m2 v u - (c+d*mass v)) ≤ Q f*t*mu v u^2 := by
    let W := fun x => (1-t)*w x+t*v x
    have hW : Box W := hw.conv hv (Ioo_subset_Icc_self ht)
    have ht' : 0 < mass W := by
      rw [mass_mix hw hv]
      exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht.2) hm) (mul_nonneg ht.1.le hv.nn)
    have hh := h.best.var_bound hd h.feas.lp hq hu fit.eq hW
    rw [var_eq hW hu,center] at hh
    have h₂ : m2 W u = (1-t)*1+t*m2 v u := by
      have he : m2 W u = (1-t)*m2 w u +t*m2 v u := mu_mix hw hv hu.sq t
      rw [he,fit.norm]
    rw [h₂,mu_mix hw hv hu,fit.mean,mul_zero,zero_add] at hh
    have hm' := mul_le_mul_of_nonneg_left hh ht'.le
    have he (x : ℝ) :
        mass W * (Q f * ((1-t)*1+t*m2 v u-x/mass W*x)) =
        mass W * Q f * ((1-t)*1+t*m2 v u) - Q f*x^2 := by field_simp
    rw [he] at hm'
    rw [← mass_mix hw hv t]
    change mass W * _ ≤ _
    apply le_of_mul_le_mul_left _ ht.1
    have e : mass W * (c+d*mass W) = mass W * ((1-t)*Q f+t*(c+d*mass v)) := by
      congr 1;rw [h.eq,mass_mix hw hv];ring
    rw [e] at hm'
    linarith only [hm']
  have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hz := le_of_tendsto_of_tendsto
    (((((tendsto_const_nhds (x := (1:ℝ))).sub ht).mul_const (mass w)).add
      (ht.mul_const (mass v))).mul_const (Q f*m2 v u - (c+d*mass v)))
    ((ht.const_mul (Q f)).mul_const (mu v u^2))
    (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) hi)
  simp only [sub_zero,one_mul,zero_mul,add_zero,mul_zero] at hz
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hz hm)


lemma eq_from_int {μ : Measure ℝ} (hf : Integrable f μ) (hg : Integrable v μ)
    (h : ∀ᵐ x ∂μ, f x ≤ v x) (he : (∫ x, v x ∂μ) ≤ ∫ x, f x ∂μ) : f =ᵐ[μ] v := by
  have hn : 0 ≤ᵐ[μ] (v-f) := h.mono fun _ hx => sub_nonneg.mpr hx
  have hz : (∫ x, (v-f) x ∂μ) = 0 := by
    apply le_antisymm _ (integral_nonneg_of_ae hn)
    simpa only [Pi.sub_apply,integral_sub hg hf,sub_nonpos] using he
  exact ((integral_eq_zero_iff_of_nonneg_ae hn (hg.sub hf)).mp hz).mono fun x hx =>
    (sub_eq_zero.mp hx).symm

def Cut (w u : ℝ → ℝ) (L d : ℝ) : Prop :=
  ∀ᵐ x ∂circ, (d < L*u x^2 → w x = 1) ∧ (L*u x^2 < d → w x = 0)

lemma threshold (h : Win d c w f) (hd : 0 ≤ d) (hq : 0 < Q f)
    (fit : Fit w f u a) : Cut w u (Q f) d := by
  let s := {x | d < Q f * u x^2}
  let p := fun x => Q f*u x^2 - d
  have hp : Bd p := .ofC (((continuous_const.mul (fit.cont.pow 2))).sub continuous_const)
  have hs : MeasurableSet s :=
    measurableSet_lt measurable_const (measurable_const.mul (fit.cont.measurable.pow_const _))
  let g := s.indicator (fun _ => (1:ℝ))
  have hg : Box g := box_ind hs
  have hw := h.feas.box
  have val (y) (hy : Box y) : (∫ x, y x*p x ∂circ) = Q f*m2 y u - d*mass y := by
    have he (x) : y x*p x = Q f*(y x*u x^2)-d*y x := by unfold p;ring
    simp_rw [he]
    rw [integral_sub ((hy.bd.mul (Bd.ofC fit.cont).sq).int.const_mul _) (hy.int.const_mul _),
      integral_const_mul,integral_const_mul];rfl
  have hh : (fun x => w x*p x) =ᵐ[circ] (fun x => g x*p x) := by
    apply eq_from_int (hw.bd.mul hp).int (hg.bd.mul hp).int
    · filter_upwards [hw.lo,hw.hi] with x hx hy
      by_cases h' : x ∈ s
      · have hpos : 0 ≤ p x := sub_nonneg.mpr (le_of_lt h')
        simp only [g,indicator_of_mem h',one_mul]
        exact mul_le_of_le_one_left hpos hy
      · have hn : p x ≤ 0 := sub_nonpos.mpr (le_of_not_gt h')
        simp only [g,indicator_of_notMem h',zero_mul]
        exact mul_nonpos_of_nonneg_of_nonpos hx hn
    · rw [val g hg,val w hw,fit.norm,mul_one]
      linarith [win_direction h hd hq fit hg,h.eq]
  filter_upwards [hh] with x hx
  change w x*p x = g x*p x at hx
  constructor
  · intro h'
    exact (mul_right_cancel₀ (sub_pos.mpr h').ne' hx).trans (indicator_of_mem (s := s) h' _)
  · intro h'
    exact (mul_right_cancel₀ (sub_neg.mpr h').ne hx).trans (indicator_of_notMem (s := s) h'.not_gt _)

end
end SN

/-! ## Two-point rearrangement with the density carried along -/

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace


variable {f g w : ℝ → ℝ}
def sw (f : ℝ → ℝ) (p : ℝ) (g : ℝ → ℝ) (x : ℝ) :=
  if sin (x-p) * (f x - f (2*p-x)) < 0 then g (2*p-x) else g x

lemma sw_ref (f g : ℝ → ℝ) (p x : ℝ) :
    sw f p g (2*p-x) = if sin (x-p)*(f x - f (2*p-x)) < 0 then g x else g (2*p-x) := by
  unfold sw
  rw [sub_sub_cancel,show 2*p-x-p=-(x-p) by ring,sin_neg,← neg_sub (f x),neg_mul_neg]

lemma sw_twice (f g : ℝ → ℝ) (p : ℝ) : sw f p (sw f p g) = g := by
  funext x
  rw [sw,sw_ref,sw];split <;> rfl

lemma sw_per (hf : Per f) (p : ℝ) (hg : Per g) : Per (sw f p g) := by
  intro x
  rw [sw,sw,add_sub_right_comm,sin_add_two_pi,hf,hg,← sub_sub,hf.sub_eq,hg.sub_eq]

lemma sw_lp (hp : Per f) (hf : MemLp f 2 circ) (p : ℝ) (h : MemLp g 2 circ)
    (hg : Per g) : MemLp (sw f p g) 2 circ := by
  classical
  let S := {x | sin (x-p)*(f x - f (2*p-x)) < 0}
  have hs : NullMeasurableSet S circ :=
    nullMeasurableSet_lt ((show Measurable (fun x => sin (x-p)) by fun_prop).aemeasurable.mul
      (hf.aemeasurable.sub (minusLp hp hf (2*p)).aemeasurable)) aemeasurable_const
  obtain ⟨T,_,hT,he⟩ := hs.exists_measurable_superset_ae_eq
  apply ((minusLp hg h (2*p)).restrict T |>.piecewise hT (h.restrict Tᶜ)).ae_eq
  filter_upwards [he] with x hx
  change (x ∈ T) = (x ∈ S) at hx
  simp only [Set.piecewise,hx,S,mem_setOf_eq,sw]

lemma sw_prop {P : ℝ → Prop} (f : ℝ → ℝ) (p : ℝ) (hg : Per g)
    (h : ∀ᵐ x ∂circ, P (g x)) : ∀ᵐ x ∂circ, P (sw f p g x) := by
  have he := ae_minus (2*p) (ae_per (hg.comp P) h)
  filter_upwards [h,ae_restrict_of_ae he] with x hx hy
  rw [sw];split <;> assumption

lemma sw_int (hp : Per f) (p : ℝ) (hg : Per g)
    (h : Integrable g circ) (k : Integrable (sw f p g) circ) :
    (∫ x, sw f p g x ∂circ) = ∫ x, g x ∂circ := by
  have hi (v : ℝ → ℝ) (hv : Per v) (hi : Integrable v circ) :
      (∫ x, v x + v (2*p-x) ∂circ) = 2*(∫ x, v x ∂circ) := by
    have hi' : Integrable (fun x => v (2*p-x)) circ := by
      apply (segInt tau.le).mpr
      simpa using (per_int hv hi (2*p) (2*p-2*π)).comp_sub_left (2*p)
    rw [integral_add hi hi',circ_sub hv];ring
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [← hi _ hg h,← hi _ (sw_per hp p hg) k]
  apply integral_congr_ae;filter_upwards with x
  simp only [sw_ref];rw [sw];split <;> ring


lemma sw_mul (f g w : ℝ → ℝ) (p : ℝ) :
    sw f p (fun x => w x*g x) = fun x => sw f p w x * sw f p g x := by
  funext x; simp only [sw];split <;> rfl
lemma sw_sq (f g : ℝ → ℝ) (p : ℝ) :
    sw f p (fun x => g x^2) = fun x => sw f p g x ^ 2 := by
  funext x; simp only [sw];split <;> rfl

lemma sw_bd (hp : Per f) (hf : MemLp f 2 circ) (p : ℝ) (hg : Per g) (h : Bd g) :
    Bd (sw f p g) := by
  obtain ⟨M,hM⟩ := h.bound
  exact ⟨(sw_lp hp hf p h.lp hg).aestronglyMeasurable, M, sw_prop f p hg (P := fun x => |x| ≤ M) hM⟩

lemma sw_box (hp : Per f) (hf : MemLp f 2 circ) (p : ℝ) (hg : Per w) (h : Box w) :
    Box (sw f p w) :=
  ⟨(sw_bd hp hf p hg h.bd).meas,sw_prop f p hg (P := fun x => 0 ≤ x) h.lo,
    sw_prop f p hg (P := fun x => x ≤ 1) h.hi⟩

lemma test_ae {v z r s : ℝ → ℝ} (hv : v =ᵐ[circ] w) (hz : z =ᵐ[circ] f)
    (hr : r =ᵐ[circ] s)
    (h : 2*(∫ x, z x*r x ∂circ) ≤ 1 + ∫ x, v x*r x^2 ∂circ) :
    2*(∫ x, f x*s x ∂circ) ≤ 1 + ∫ x, w x*s x^2 ∂circ := by
  have h₁ := integral_congr_ae (μ := circ)
    (show (fun x => z x*r x) =ᵐ[circ] fun x => f x*s x from
      (hz.and hr).mono fun x hx => congrArg₂ (· * ·) hx.1 hx.2)
  have h₂ := integral_congr_ae (μ := circ)
    (show (fun x => v x*r x^2) =ᵐ[circ] fun x => w x*s x^2 from
      (hv.and hr).mono fun x hx => congrArg₂ (· * ·) hx.1 (congrArg (· ^2) hx.2))
  rwa [← h₁,← h₂]

lemma sw_feas (h : Feas w f) (hp : Per f) (hw : Per w) (p : ℝ) :
    Feas (sw f p w) (sw f p f) := by
  have hF := sw_lp hp h.lp p h.lp hp
  have hW := sw_box hp h.lp p hw h.box
  have he : (∫ x, sw f p f x^2 ∂circ) = ∫ x, f x^2 ∂circ := by
    rw [← sw_sq]
    exact sw_int hp p (per_sq hp) h.lp.integrable_sq (by rw [sw_sq];exact hF.integrable_sq)
  refine ⟨hW,hF,he.le.trans h.bound, (sw_int hp p hp (int_two h.lp)
    (int_two hF)).trans h.mean,?_⟩
  intro g hg
  apply test_ae EventuallyEq.rfl EventuallyEq.rfl (wrap_eq g)
  have hu := hg.ae (wrap_eq g).symm
  have hs := sw_bd hp h.lp p (per_wrap g) hu
  have ht := h.test _ hs
  have h₁ := sw_int (g := fun x => f x*sw f p (wrap g) x) hp p (hp.mul (sw_per hp p (per_wrap g)))
    (hs.pair h.lp) (by rw [sw_mul,sw_twice];exact hu.pair hF)
  have h₂ := sw_int (g := fun x => w x*sw f p (wrap g) x^2) hp p (hw.mul (per_sq (sw_per hp p (per_wrap g))))
    (h.box.bd.mul hs.sq).int (by rw [sw_mul,sw_sq,sw_twice];exact (hW.bd.mul hu.sq).int)
  rw [sw_mul,sw_twice] at h₁
  rw [sw_mul,sw_sq,sw_twice] at h₂
  rwa [h₁,h₂]

end
end SN

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace


def D (x y : ℝ) := K (x-y)-K (x+y)

lemma Dsym (x y : ℝ) : D x y = D y x := by
  rw [D,D,← neg_sub (y) x,Kneg,add_comm]

lemma Dpos {x y : ℝ} (hx : x ∈ Ioo 0 π) (hy : y ∈ Ioo 0 π) (hne : x ≠ y) :
    0 < D x y := by
  have h : 0 < sin ((x+y)/2) :=
    sin_pos_of_pos_of_lt_pi (by linarith [hx.1,hy.1]) (by linarith [hx.2,hy.2])
  have hp : 0 < |sin ((x-y)/2)| := by
    rcases lt_or_gt_of_ne hne with h'|h'
    · rw [← abs_neg,← sin_neg]
      exact abs_pos.mpr (sin_pos_of_pos_of_lt_pi (by linarith)
        (by linarith [hx.1,hy.2])).ne'
    exact abs_pos.mpr (sin_pos_of_pos_of_lt_pi (by linarith)
      (by linarith [hx.2,hy.1])).ne'
  have hl : |sin ((x-y)/2)| < sin ((x+y)/2) := by
    apply (sq_lt_sq₀ hp.le h.le).mp
    rw [sq_abs]
    have he (z : ℝ) : 2*sin (z/2)^2 = 1-cos z := by
      have hh := cos_two_mul' (z/2)
      rw [mul_div_cancel₀ _ two_ne_zero] at hh
      linarith [sin_sq_add_cos_sq (z/2)]
    have h₁ := he (x+y)
    have h₂ := he (x-y)
    rw [cos_add] at h₁
    rw [cos_sub] at h₂
    linarith [mul_pos (sin_pos_of_pos_of_lt_pi hx.1 hx.2) (sin_pos_of_pos_of_lt_pi hy.1 hy.2)]
  rw [D,K,K,sub_pos,neg_lt_neg_iff,abs_of_pos h]
  exact log_lt_log (by positivity) (by linarith)

lemma Dae {x : ℝ} (hx : x ∈ Ioo 0 π) : ∀ᵐ y ∂hemi, 0 < D x y := by
  filter_upwards [in_seg, off_atom x] with y hy hn using Dpos hx hy hn.symm

lemma DL (x : ℝ) : MemLp (D x) 2 hemi :=
  (toHemi (minusLp Kper KL x)).sub (toHemi (plusLp Kper KL x))

variable {f g : ℝ → ℝ}

lemma pair_hemi (hp : Per f) (hf : MemLp f 2 circ) (hg : Per g) (h : MemLp g 2 circ)
    (p : ℝ) :
    Integrable (fun x => f (p+x)*g (p+x)+f (p-x)*g (p-x)) hemi ∧
    (∫ x, f x*g x ∂circ) = ∫ x, f (p+x)*g (p+x)+f (p-x)*g (p-x) ∂hemi := by
  have h₁ := intPair (toHemi (plusLp hp hf p)) (toHemi (plusLp hg h p))
  have h₂ := intPair (toHemi (minusLp hp hf p)) (toHemi (minusLp hg h p))
  exact ⟨h₁.add h₂,by rw [integral_add h₁ h₂];exact split_circ (hp.mul hg) (intPair hf h) p⟩

def face (f : ℝ → ℝ) (p x y : ℝ) := K (x-y)*f (p+y)+K (x+y)*f (p-y)

lemma face_pair (hp : Per f) (hf : MemLp f 2 circ) (p x : ℝ) :
    Integrable (face f p x) hemi ∧ V f (p+x) = ∫ y, face f p x y ∂hemi := by
  rw [V_kernel hp hf]
  have h := pair_hemi (per_sub Kper (p+x)) (minusLp Kper KL _) hp hf p
  unfold face
  simpa only [add_sub_add_left_eq_sub,show ∀ y, p+x-(p-y)=x+y by intro y;ring,face] using h

lemma face_neg (f : ℝ → ℝ) (p x y : ℝ) :
    face f p (-x) y = K (x+y)*f (p+y)+K (x-y)*f (p-y) := by
  rw [face, show -x-y=-(x+y) by ring,show -x+y=-(x-y) by ring,Kneg,Kneg]

def pairK (f : ℝ → ℝ) (p x y : ℝ) :=
  face f p x y * f (p+x) + face f p (-x) y * f (p-x)
def pairQ (f : ℝ → ℝ) (p x : ℝ) := V f (p+x)*f (p+x)+V f (p-x)*f (p-x)

lemma pair_eq (hp : Per f) (hf : MemLp f 2 circ) (p x : ℝ) :
    Integrable (pairK f p x) hemi ∧ pairQ f p x = ∫ y, pairK f p x y ∂hemi := by
  obtain ⟨h₁,e₁⟩ := face_pair hp hf p x
  obtain ⟨h₂,e₂⟩ := face_pair hp hf p (-x)
  rw [← sub_eq_add_neg] at e₂
  unfold pairK pairQ
  exact ⟨(h₁.mul_const _).add (h₂.mul_const _), by
    rw [integral_add (h₁.mul_const _) (h₂.mul_const _),integral_mul_const,
      integral_mul_const,e₁,e₂]⟩

lemma Q_pair (hp : Per f) (hf : MemLp f 2 circ) (p : ℝ) :
    Integrable (pairQ f p) hemi ∧ Q f = ∫ x, pairQ f p x ∂hemi := by
  rw [← Vself hf]; exact pair_hemi (Vp _) (VM hf) hp hf p


def dif (f : ℝ → ℝ) (p x : ℝ) := f (p+x) - f (p-x)

lemma difLp (hp : Per f) (hf : MemLp f 2 circ) (p : ℝ) :
    MemLp (dif f p) 2 hemi :=
  (toHemi (plusLp hp hf p)).sub (toHemi (minusLp hp hf p))

lemma sw_sides (f : ℝ → ℝ) (p : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 π) :
    sw f p f (p+x)+sw f p f (p-x)=f (p+x)+f (p-x) ∧
    dif (sw f p f) p x = |dif f p x| := by
  have h0 := sin_pos_of_pos_of_lt_pi hx.1 hx.2
  rw [dif,dif,sw,show p-x=2*p-(p+x) by ring,sw_ref,add_sub_cancel_left,
    show 2*p-(p+x) = p-x by ring]
  split_ifs with h
  · rw [abs_of_neg (neg_of_mul_neg_right h h0.le)]
    constructor <;> ring
  · rw [abs_of_nonneg (nonneg_of_mul_nonneg_right (le_of_not_gt h) h0)]
    constructor <;> ring

lemma pair_exp (f : ℝ → ℝ) (p x y : ℝ) :
    2*pairK f p x y =
      (K (x-y)+K (x+y))*(f (p+x)+f (p-x))*(f (p+y)+f (p-y)) +
        D x y * (dif f p x * dif f p y) := by
  rw [pairK,face_neg,face,D,dif,dif];ring

lemma pair_sw (f : ℝ → ℝ) (p : ℝ) {x y : ℝ}
    (hx : x ∈ Ioo 0 π) (hy : y ∈ Ioo 0 π) (hd : 0 < D x y) :
    pairK f p x y ≤ pairK (sw f p f) p x y ∧
    (pairK f p x y = pairK (sw f p f) p x y → 0 ≤ dif f p x * dif f p y) := by
  have he : 2*pairK (sw f p f) p x y - 2*pairK f p x y =
      D x y*(|dif f p x * dif f p y| - dif f p x*dif f p y) := by
    rw [pair_exp,pair_exp,(sw_sides f p hx).1,(sw_sides f p hy).1,
      (sw_sides f p hx).2,(sw_sides f p hy).2,abs_mul];ring
  constructor
  · linarith only [he,mul_nonneg hd.le (sub_nonneg.mpr (le_abs_self (dif f p x * dif f p y)))]
  · intro hh
    rw [hh,sub_self] at he
    exact abs_eq_self.mp (sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left hd.ne'))

lemma ordered (hp : Per f) (hf : MemLp f 2 circ) (p : ℝ)
    (h : Q (sw f p f) ≤ Q f) :
    (∀ᵐ x ∂hemi, 0 ≤ dif f p x) ∨ (∀ᵐ x ∂hemi, dif f p x ≤ 0) := by
  let g := sw f p f
  have hgp : Per g := sw_per hp p hp
  have hg : MemLp g 2 circ := sw_lp hp hf p hf hp
  have hu {x : ℝ} (hx : x ∈ Ioo 0 π) : ∀ᵐ y ∂hemi,
      pairK f p x y ≤ pairK g p x y ∧
      (pairK f p x y = pairK g p x y → 0 ≤ dif f p x*dif f p y) :=
    (in_seg.and (Dae hx)).mono fun _ hy => pair_sw f p hx hy.1 hy.2
  obtain ⟨hi,he⟩ := Q_pair hp hf p
  obtain ⟨hi',he'⟩ := Q_pair hgp hg p
  have heq : pairQ f p =ᵐ[hemi] pairQ g p := by
    apply eq_from_int hi hi' _ (by rwa [← he,← he'])
    filter_upwards [in_seg] with x hx
    rw [(pair_eq hp hf p x).2,(pair_eq hgp hg p x).2]
    exact integral_mono_ae (pair_eq hp hf p x).1 (pair_eq hgp hg p x).1
      ((hu hx).mono fun _ hh => hh.1)
  by_cases ht : ∀ᵐ x ∂hemi, 0 ≤ dif f p x
  · exact .inl ht
  right
  have hneg : ∃ x, x ∈ Ioo 0 π ∧ pairQ f p x = pairQ g p x ∧ dif f p x < 0 := by
    by_contra! hno
    exact ht ((in_seg.and heq).mono fun x hh => hno x hh.1 hh.2)
  obtain ⟨x,hx,heq',hn⟩ := hneg
  rw [(pair_eq hp hf p x).2,(pair_eq hgp hg p x).2] at heq'
  have hy := eq_from_int (pair_eq hp hf p x).1 (pair_eq hgp hg p x).1
    ((hu hx).mono fun _ hh => hh.1) heq'.ge
  filter_upwards [hy,hu hx] with y hy' hyy
  exact nonpos_of_mul_nonneg_right (hyy.2 hy') hn

end
end SN

/-! ## Orientation by the first Fourier mode -/

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace


variable {f w u : ℝ → ℝ} {d c a : ℝ}

lemma Feas.ae {v g : ℝ → ℝ} (h : Feas w f) (hw : w =ᵐ[circ] v) (hf : f =ᵐ[circ] g) :
    Feas v g := by
  refine ⟨⟨h.box.meas.congr hw,?_,?_⟩,h.lp.ae_eq hf,?_, ?_,
    fun _ hu => test_ae hw hf EventuallyEq.rfl (h.test _ hu)⟩
  · filter_upwards [h.box.lo,hw] with x hx he; rwa [← he]
  · filter_upwards [h.box.hi,hw] with x hx he; rwa [← he]
  · exact le_trans (integral_congr_ae
      (hf.mono fun x hx => congrArg (· ^2) hx.symm)).le h.bound
  · exact (integral_congr_ae hf.symm).trans h.mean

lemma Win.ae {v g : ℝ → ℝ} (h : Win d c w f) (hw : w =ᵐ[circ] v) (hf : f =ᵐ[circ] g) :
    Win d c v g := by
  exact ⟨h.best,h.feas.ae hw hf,by rw [← Q_ae hf,h.eq,mass,mass,integral_congr_ae hw]⟩

lemma Win.ord (h : Win d c w f) (hp : Per f) (p : ℝ) :
    (∀ᵐ x ∂hemi, 0 ≤ dif f p x) ∨ (∀ᵐ x ∂hemi, dif f p x ≤ 0) := by
  have hw := h.ae (wrap_eq w).symm EventuallyEq.rfl
  have hg := sw_feas hw.feas hp (per_wrap _) p
  apply ordered hp h.feas.lp p
  apply (h.best _ _ hg).trans_eq
  have hm : mass (sw f p (wrap w)) = mass (wrap w) :=
    sw_int hp p (per_wrap _) hw.feas.box.int hg.box.int
  rw [hm,hw.eq]

lemma difV (hp : Per f) (hf : MemLp f 2 circ) (p x : ℝ) :
    dif (V f) p x = ∫ y, D x y * dif f p y ∂hemi := by
  obtain ⟨h₁,e₁⟩ := face_pair hp hf p x
  obtain ⟨h₂,e₂⟩ := face_pair hp hf p (-x)
  rw [← sub_eq_add_neg] at e₂
  rw [dif,e₁,e₂,← integral_sub h₁ h₂]
  apply integral_congr_ae;filter_upwards with y
  simp only [face_neg];rw [face,D,dif];ring

lemma Sproj (hp : Per f) (hf : MemLp f 2 circ) (p : ℝ) :
    B f 0 * cos p - A f 0 * sin p = ∫ y, sin y * dif f p y ∂hemi := by
  rw [show cos p = co 0 p by simp [co,fr],show sin p = si 0 p by simp [si,fr],
    ← B_add hp hf,B,(pair_hemi (per_add hp p) (plusLp hp hf _) (siP _) (siM _) 0).2]
  apply integral_congr_ae;filter_upwards with y
  simp only [zero_add,zero_sub,si_neg,dif,si,fr,Nat.cast_add,Nat.cast_zero,
    Nat.cast_one,sin_neg,one_mul,← sub_eq_add_neg];ring


lemma pos_weight {μ : Measure ℝ} {v g : ℝ → ℝ}
    (hv : MemLp v 2 μ) (hg : MemLp g 2 μ) (hp : ∀ᵐ x ∂μ, 0 < v x)
    (hs : (∀ᵐ x ∂μ, 0 ≤ g x) ∨ (∀ᵐ x ∂μ, g x ≤ 0)) :
    ((∫ x, v x*g x ∂μ) = 0 ↔ g =ᵐ[μ] 0) ∧
    ((∫ x, v x*g x ∂μ) < 0 ↔ (∀ᵐ x ∂μ, g x ≤ 0) ∧ ¬ g =ᵐ[μ] 0) := by
  have hi := intPair hv hg
  have hz : (∫ x, v x*g x ∂μ) = 0 ↔ g =ᵐ[μ] 0 := by
    refine ⟨fun he => ?_,fun h => integral_eq_zero_of_ae
      (h.mono fun x hx => by simp [hx])⟩
    have h0 : (fun x => v x*g x) =ᵐ[μ] 0 := by
      rcases hs with h|h
      · apply (integral_eq_zero_iff_of_nonneg_ae _ hi).mp he
        exact (hp.and h).mono fun _ hh => mul_nonneg hh.1.le hh.2
      · exact eq_from_int hi (integrable_zero _ _ _)
          ((hp.and h).mono fun _ hh => mul_nonpos_of_nonneg_of_nonpos hh.1.le hh.2) (by simp [he])
    exact (hp.and h0).mono fun _ hh => (mul_eq_zero.mp hh.2).resolve_left hh.1.ne'
  refine ⟨hz, fun h => ⟨?_,mt hz.mpr h.ne⟩,fun ⟨h,h'⟩ => ?_⟩
  · apply hs.resolve_left
    exact fun h' => h.not_ge (integral_nonneg_of_ae
      ((hp.and h').mono fun _ hh => mul_nonneg hh.1.le hh.2))
  · exact lt_of_le_of_ne (integral_nonpos_of_ae
      ((hp.and h).mono fun _ hh => mul_nonpos_of_nonneg_of_nonpos hh.1.le hh.2)) (mt hz.mp h')

lemma Vsign (h : Win d c w f) (hp : Per f) (p : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 π) :
    (dif (V f) p x = 0 ↔ B f 0 * cos p - A f 0 * sin p = 0) ∧
    (dif (V f) p x < 0 ↔ B f 0 * cos p - A f 0 * sin p < 0) := by
  have hf := h.feas.lp
  have h₁ := pos_weight (DL x) (difLp hp hf p) (Dae hx) (h.ord hp p)
  have h₂ := pos_weight (contLp continuous_sin) (difLp hp hf p)
    (in_seg.mono fun _ hx' => sin_pos_of_pos_of_lt_pi hx'.1 hx'.2) (h.ord hp p)
  rw [difV hp hf,Sproj hp hf]
  exact ⟨h₁.1.trans h₂.1.symm,h₁.2.trans h₂.2.symm⟩

lemma first_nonzero (h : Win d c w f) (hp : Per f) (hq : 0 < Q f) :
    A f 0 ≠ 0 ∨ B f 0 ≠ 0 := by
  by_contra! hh
  have he (x) (hx : x ∈ Ioo 0 (2*π)) : V f x = V f 0 := by
    have hz := (Vsign h hp (x/2) (x := x/2) ⟨by linarith [hx.1],by linarith [hx.2]⟩).1.mpr
      (by rw [hh.1,hh.2];ring)
    rwa [dif,add_halves,sub_self,sub_eq_zero] at hz
  have hu : Q f = V f 0 * (∫ x, f x ∂circ) := by
    rw [← Vself h.feas.lp,← integral_const_mul]
    exact integral_congr_ae (in_seg.mono fun x hx => congrArg (· * f x) (he x hx))
  rw [hu,h.feas.mean,mul_zero] at hq
  exact lt_irrefl _ hq


structure Axis (f : ℝ → ℝ) (p r : ℝ) : Prop where
  pos : 0 < r
  fst : A f 0 = r*cos p
  snd : B f 0 = r*sin p

lemma exists_axis (h : Win d c w f) (hp : Per f) (hq : 0 < Q f) :
    ∃ p r, Axis f p r := by
  let z : ℂ := ⟨A f 0,B f 0⟩
  have hn : z ≠ 0 := by
    intro he
    rcases first_nonzero h hp hq with ha|hb
    · exact ha (congrArg Complex.re he)
    · exact hb (congrArg Complex.im he)
  exact ⟨z.arg,‖z‖,norm_pos_iff.mpr hn,(Complex.norm_mul_cos_arg z).symm,
    (Complex.norm_mul_sin_arg z).symm⟩

lemma even_axis (h : Win d c w f) (hp : Per f) (hq : 0 < Q f) (hz : B f 0 = 0) :
    ∃ p r, Axis f p r ∧ (p = 0 ∨ p = π) := by
  rcases lt_or_gt_of_ne ((first_nonzero h hp hq).resolve_right (not_not.mpr hz)) with h₁|h₁
  · exact ⟨π,-A f 0,⟨neg_pos.mpr h₁,by simp,by simp [hz]⟩,.inr rfl⟩
  exact ⟨0,A f 0,⟨h₁,by simp,by simp [hz]⟩,.inl rfl⟩

lemma oriented {p r : ℝ} (h : Win d c w f) (hp : Per f) (hq : 0 < Q f)
    (fit : Fit w f u a) (ha : Axis f p r) :
    (∀ x ∈ Ioo 0 π, u (p+x) = u (p-x)) ∧
    StrictAntiOn (fun x => u (p+x)) (Icc 0 π) := by
  have hv (l x) : dif (V f) l x = Q f * (u (l+x)-u (l-x)) := by
    rw [dif,fit.eq,fit.eq];ring
  constructor
  · intro x hx
    have h0 := (Vsign h hp p hx).1.mpr (by rw [ha.fst,ha.snd];ring)
    rw [hv] at h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hq.ne')
  intro x hx y hy hxy
  have ht : (y-x)/2 ∈ Ioo 0 π :=
    ⟨by linarith,by linarith [hy.2,hx.1,pi_pos]⟩
  have hl : (y+x)/2 ∈ Ioo 0 π :=
    ⟨by linarith [hx.1],by linarith [hy.2]⟩
  have hs := (Vsign h hp (p+(y+x)/2) ht).2.mpr (by
    rw [ha.fst,ha.snd,sin_add,cos_add]
    have hz := mul_pos ha.pos (sin_pos_of_pos_of_lt_pi hl.1 hl.2)
    calc
      _ = -(r*sin ((y+x)/2))*(cos p^2+sin p^2) := by ring
      _ < 0 := by rw [cos_sq_add_sin_sq,mul_one];exact neg_lt_zero.mpr hz)
  rw [hv,show p+(y+x)/2+(y-x)/2=p+y by ring,show p+(y+x)/2-(y-x)/2=p+x by ring] at hs
  exact sub_neg.mp (neg_of_mul_neg_right hs hq.le)

end
end SN

/-! ## Strict comparison of the reflected potential -/

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace


variable {w f u : ℝ → ℝ} {p r d c a t : ℝ}

structure Peak (w f u : ℝ → ℝ) (p a t : ℝ) : Prop where
  pw : Per w
  pf : Per f
  hw : Box w
  hf : MemLp f 2 circ
  pos : 0 < Q f
  fit : Fit w f u a
  even : ∀ x ∈ Ioo 0 π, u (p+x) = u (p-x)
  fall : StrictAntiOn (fun x => u (p+x)) (Icc 0 π)
  tn : 0 ≤ t
  cut : ∀ᵐ x ∂circ, (t < |u x| → w x = 1) ∧ (|u x| < t → w x = 0)

lemma peak_of_win (h : Win d c w f) (hp : Per f) (hw : Per w)
    (hd : 0 ≤ d) (hq : 0 < Q f) (ha : Axis f p r) :
    ∃ u a, Peak w f u p a √(d/Q f) := by
  obtain ⟨u,a,hfit⟩ := fit_win h hd hq
  obtain ⟨he,hfall⟩ := oriented h hp hq hfit ha
  refine ⟨u,a,hw,hp,h.feas.box,h.feas.lp,hq,hfit,he,hfall,sqrt_nonneg _,?_⟩
  filter_upwards [threshold h hd hq hfit] with x hx
  constructor
  · intro h'
    apply hx.1
    have hm := (sq_lt_sq₀ (sqrt_nonneg _) (abs_nonneg _)).mpr h'
    rwa [sq_sqrt (div_nonneg hd hq.le),sq_abs,div_lt_iff₀' hq] at hm
  · intro h'
    apply hx.2
    have hm := (sq_lt_sq₀ (abs_nonneg _) (sqrt_nonneg _)).mpr h'
    rwa [sq_sqrt (div_nonneg hd hq.le),sq_abs,lt_div_iff₀' hq] at hm

lemma both_sides {P : ℝ → Prop} (hp : Function.Periodic P (2*π))
    (h : ∀ᵐ x ∂circ, P x) (p : ℝ) : ∀ᵐ x ∂hemi, P (p+x) ∧ P (p-x) := by
  have hg := ae_per hp h
  exact ae_restrict_of_ae ((ae_plus p hg).and (ae_minus p hg))

lemma Peak.piece (h : Peak w f u p a t) :
    ∀ᵐ x ∂hemi,
      (0 ≤ w (p+x) ∧ 0 ≤ w (p-x)) ∧
      (t < |u (p+x)| → w (p+x) = 1 ∧ w (p-x) = 1) ∧
      (|u (p+x)| < t → w (p+x) = 0 ∧ w (p-x) = 0) ∧
      f (p+x) = w (p+x)*u (p+x) ∧ f (p-x) = w (p-x)*u (p+x) := by
  have hw := both_sides (h.pw.comp (fun y => 0 ≤ y)) h.hw.lo p
  have ht := both_sides (P := fun x =>
    (t < |u x| → w x = 1) ∧ (|u x| < t → w x = 0))
    (by intro x;dsimp only;rw [h.pw,h.fit.per]) h.cut p
  have hf := both_sides (P := fun x => f x = w x*u x)
    (by intro x;dsimp only;rw [h.pw,h.pf,h.fit.per]) h.fit.ch p
  filter_upwards [in_seg,hw,ht,hf] with x hx h₁ h₂ h₃
  dsimp only [Function.comp_apply] at h₁ h₂ h₃
  rw [← h.even _ hx] at h₂ h₃
  exact ⟨h₁,fun hl => ⟨h₂.1.1 hl,h₂.2.1 hl⟩,fun hl => ⟨h₂.1.2 hl,h₂.2.2 hl⟩,h₃⟩

lemma Peak.signs (h : Peak w f u p a t) :
    t < u (p+0) ∧ u (p+π) < -t := by
  have h0 := (split_circ h.pf (int_two h.hf) p).symm.trans
    ((integral_congr_ae h.fit.ch).trans h.fit.mean)
  let F := fun x => f (p+x)+f (p-x)
  have h₁ := int_two (toHemi (plusLp h.pf h.hf p))
  have h₂ := int_two (toHemi (minusLp h.pf h.hf p))
  have hi : Integrable F hemi := h₁.add h₂
  have hm : (∫ x, F x ∂hemi) = 0 := by unfold F;rw [integral_add h₁ h₂];exact h0
  have hn : ¬ F =ᵐ[hemi] 0 := by
    intro he
    have hu : (1:ℝ)=0 := by
      rw [← h.fit.norm,m2,split_circ (f := fun x => w x*u x^2) (h.pw.mul (per_sq h.fit.per))
        (h.hw.bd.mul (Bd.ofC h.fit.cont).sq).int p]
      have hj (s : ℝ → ℝ) (hs : MemLp s 2 circ) (hp : Per s) :=
        int_two (toHemi (plusLp hp hs p))
      rw [← integral_add (hj _ (h.hw.bd.mul (Bd.ofC h.fit.cont).sq).lp (h.pw.mul (per_sq h.fit.per)))
        (int_two (toHemi (minusLp (f := fun x => w x*u x^2) (h.pw.mul (per_sq h.fit.per))
          (h.hw.bd.mul (Bd.ofC h.fit.cont).sq).lp p)))]
      apply integral_eq_zero_of_ae
      filter_upwards [in_seg,h.piece,he] with x hx hv hz
      change f (p+x)+f (p-x)=0 at hz
      rw [hv.2.2.2.1,hv.2.2.2.2] at hz
      simp only [Pi.zero_apply,← h.even x hx]
      linarith only [congrArg (· * u (p+x)) hz]
    exact one_ne_zero hu
  constructor
  · by_contra! htop
    apply hn
    apply eq_from_int hi (integrable_zero _ _ _) _ (by simp [hm])
    filter_upwards [in_seg,h.piece] with x hx hv
    have hl : u (p+x) < t := (h.fall (left_mem_Icc.mpr pi_pos.le)
      (Ioo_subset_Icc_self hx) hx.1).trans_le htop
    unfold F;rw [hv.2.2.2.1,hv.2.2.2.2]
    rcases le_or_gt (u (p+x)) 0 with hs|hs
    · exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hv.1.1 hs)
        (mul_nonpos_of_nonneg_of_nonpos hv.1.2 hs)
    obtain ⟨h₃,h₄⟩ := hv.2.2.1 (by rwa [abs_of_pos hs])
    simp [h₃,h₄]
  · by_contra! hbot
    apply hn
    apply (integral_eq_zero_iff_of_nonneg_ae _ hi).mp hm
    filter_upwards [in_seg,h.piece] with x hx hv
    have hl : -t < u (p+x) := hbot.trans_lt
      (h.fall (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr pi_pos.le) hx.2)
    unfold F;rw [hv.2.2.2.1,hv.2.2.2.2]
    rcases le_or_gt 0 (u (p+x)) with hs|hs
    · exact add_nonneg (mul_nonneg hv.1.1 hs) (mul_nonneg hv.1.2 hs)
    obtain ⟨h₃,h₄⟩ := hv.2.2.1 (by rw [abs_of_neg hs]; linarith)
    simp [h₃,h₄]

end
end SN

/-! ## The two active intervals on a half circle -/

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace


def ends (l j : ℝ) : Set ℝ := Ioc 0 l ∪ Ioc j π

lemma endsM (l j) : MeasurableSet (ends l j) := measurableSet_Ioc.union measurableSet_Ioc

structure Ends (w f u : ℝ → ℝ) (p a t l j : ℝ) extends Peak w f u p a t : Prop where
  left : 0 < l
  right : j < π
  ord : l ≤ j
  top : u (p+l) = t
  bot : u (p+j) = -t

variable {w f u : ℝ → ℝ} {p a t l j : ℝ}
lemma Peak.ends (h : Peak w f u p a t) : ∃ l j, Ends w f u p a t l j := by
  have hc : Continuous (fun x => u (p+x)) :=
    h.fit.cont.comp (continuous_const.add continuous_id)
  obtain ⟨hl,hj⟩ := h.signs
  have ht := h.tn
  obtain ⟨l,h₁,h₂⟩ := intermediate_value_Ioo' pi_pos.le hc.continuousOn
    (show t ∈ Ioo (u (p+π)) (u (p+0)) from ⟨by linarith,hl⟩)
  obtain ⟨j,h₃,h₄⟩ := intermediate_value_Ioo' pi_pos.le hc.continuousOn
    (show -t ∈ Ioo (u (p+π)) (u (p+0)) from ⟨hj,by linarith⟩)
  refine ⟨l,j,h,h₁.1,h₃.2,?_,h₂,h₄⟩
  by_contra! hh
  have he := h.fall (Ioo_subset_Icc_self h₃) (Ioo_subset_Icc_self h₁) hh
  dsimp only at he h₂ h₄;linarith

lemma Ends.sep (h : Ends w f u p a t l j) (ht : 0 < t) : l < j := by
  apply h.ord.lt_of_ne
  intro he
  linarith [h.top,h.bot,congrArg (fun x => u (p+x)) he]

lemma Ends.sides (h : Ends w f u p a t l j) :
    ∀ᵐ x ∂hemi, w (p+x) = (ends l j).indicator (fun _ => (1:ℝ)) x ∧
      w (p-x) = (ends l j).indicator (fun _ => (1:ℝ)) x ∧
      f (p+x) = (ends l j).indicator (fun y => u (p+y)) x ∧
      f (p-x) = (ends l j).indicator (fun y => u (p+y)) x := by
  filter_upwards [in_seg,h.piece,off_atom l,off_atom j] with x hx he hn hn'
  have hl : l ∈ Icc 0 π := ⟨h.left.le,h.ord.trans h.right.le⟩
  have hj : j ∈ Icc 0 π := ⟨h.left.le.trans h.ord,h.right.le⟩
  have hi := Ioo_subset_Icc_self hx
  rw [he.2.2.2.1,he.2.2.2.2]
  by_cases hf : x ∈ ends l j
  · have hz : t < |u (p+x)| := by
      rcases hf with hf|hf
      · have hh := h.fall hi hl (lt_of_le_of_ne hf.2 hn)
        rw [← h.top]; exact hh.trans_le (le_abs_self _)
      · have hh : u (p+x) < u (p+j) := h.fall hj hi hf.1
        rw [h.bot] at hh
        exact (lt_neg.mp hh).trans_le (neg_le_abs _)
    obtain ⟨ha,hb⟩ := he.2.1 hz
    simp [ha,hb,indicator_of_mem hf]
  · have hz : |u (p+x)| < t := by
      have hlx : l < x := lt_of_not_ge fun hh => hf (.inl ⟨hx.1,hh⟩)
      have hxj : x < j := lt_of_le_of_ne (le_of_not_gt fun hh => hf (.inr ⟨hh,hx.2.le⟩)) hn'
      exact abs_lt.mpr ⟨h.bot ▸ h.fall hi hj hxj,h.top ▸ h.fall hl hi hlx⟩
    obtain ⟨ha,hb⟩ := he.2.2.1 hz
    simp [ha,hb,indicator_of_notMem hf]

lemma ends_int {g : ℝ → ℝ} (hle : 0 ≤ l) (hlj : l ≤ j) (hj : j ≤ π) (hg : Integrable g hemi) :
    (∫ x, (ends l j).indicator g x ∂hemi) =
      (∫ x, g x ∂seg 0 l) + ∫ x, g x ∂seg j π := by
  have hl : Ioc 0 l ⊆ Ioc 0 π := Ioc_subset_Ioc le_rfl (hlj.trans hj)
  have hr : Ioc j π ⊆ Ioc 0 π := Ioc_subset_Ioc (hle.trans hlj) le_rfl
  rw [integral_indicator (endsM _ _),hemi,seg,ends,
    Measure.restrict_restrict_of_subset (union_subset hl hr)]
  exact setIntegral_union (disjoint_left.mpr fun x hx hy => hlj.not_gt
    (by exact lt_of_lt_of_le hy.1 hx.2)) measurableSet_Ioc
    (hg.mono_measure (Measure.restrict_mono hl le_rfl))
    (hg.mono_measure (Measure.restrict_mono hr le_rfl))


lemma Ends.law (h : Ends w f u p a t l j) (F : ℝ → ℝ) (hF : Continuous F) :
    (∫ x, w x*F (u x) ∂circ) =
    2*((∫ x, F (u (p+x)) ∂seg 0 l) + (∫ x, F (u (p+x)) ∂seg j π)) := by
  have hi : Continuous (fun x => F (u (p+x))) :=
    hF.comp (h.fit.cont.comp (continuous_const.add continuous_id))
  rw [← ends_int h.left.le h.ord h.right.le (contInt hi),
    split_circ (f := fun x => w x*F (u x)) (h.pw.mul (h.fit.per.comp F))
      (h.hw.bd.mul (Bd.ofC (hF.comp h.fit.cont))).int p,two_mul]
  congr 1
  · apply integral_congr_ae
    filter_upwards [h.sides] with x hx
    by_cases hs : x ∈ ends l j <;> simp [hx.1,hs]
  · apply integral_congr_ae
    filter_upwards [h.sides,in_seg] with x hx hi'
    by_cases hs : x ∈ ends l j <;> simp [hx.2.1,← h.even _ hi',hs]

lemma Ends.mass_eq (h : Ends w f u p a t l j) :
    mass w = 2*(l+(π-j)) := by
  have he := h.law _ (continuous_const (y := (1:ℝ)))
  simpa only [mass,mul_one,segOne h.left.le,segOne h.right.le,sub_zero] using he

lemma Ends.mean_eq (h : Ends w f u p a t l j) :
    (∫ x, u (p+x) ∂seg 0 l) + (∫ x, u (p+x) ∂seg j π) = 0 := by
  have he : mu w u = 2*((∫ x, u (p+x) ∂seg 0 l)+(∫ x, u (p+x) ∂seg j π)) :=
    h.law id continuous_id
  linarith [h.fit.mean]

lemma Ends.norm_eq (h : Ends w f u p a t l j) :
    2*((∫ x, u (p+x)^2 ∂seg 0 l) + (∫ x, u (p+x)^2 ∂seg j π)) = 1 :=
  (h.law (fun x => x^2) (continuous_id.pow _)).symm.trans h.fit.norm

def Nker (x y : ℝ) := K (x-y)+K (x+y)

lemma NkerL (x : ℝ) : MemLp (Nker x) 2 hemi :=
  (toHemi (minusLp Kper KL x)).add (toHemi (plusLp Kper KL x))

lemma Ends.eigen (h : Ends w f u p a t l j) (x : ℝ) :
    Q f*u (p+x)+a = (∫ y, Nker x y * u (p+y) ∂seg 0 l) +
      (∫ y, Nker x y * u (p+y) ∂seg j π) := by
  have hi : Continuous (fun y => u (p+y)) := h.fit.cont.comp (continuous_const.add continuous_id)
  rw [← h.fit.eq, (face_pair h.pf h.hf p x).2,
    ← ends_int h.left.le h.ord h.right.le (intPair (NkerL x) (contLp hi))]
  apply integral_congr_ae
  filter_upwards [h.sides] with y hy
  by_cases hs : y ∈ ends l j <;>
    simp only [face,hy.2.2.1,hy.2.2.2,Nker,indicator,hs,ite_true,ite_false] <;> ring

end
end SN

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace


variable {a b : ℝ} {u v f g : ℝ → ℝ}

lemma parts_primitive (hab : a ≤ b) (hf : Integrable f (seg a b))
    (hg : Integrable g (seg a b)) :
    (∫ x, (∫ y in a..x, f y) * g x ∂seg a b) =
    (∫ x, f x ∂seg a b) * (∫ x, g x ∂seg a b) -
      ∫ x, f x * (∫ y in a..x, g y) ∂seg a b := by
  let F := fun x => ∫ y in a..x, f y
  let G := fun x => ∫ y in a..x, g y
  have hi := (segInt hab).mp hf
  have hj := (segInt hab).mp hg
  have h₁ : deriv F =ᵐ[seg a b] f := by
    filter_upwards [in_seg,ae_restrict_of_ae hi.ae_hasDerivAt_integral] with x hx hd
    exact (hd (by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self hx) a left_mem_uIcc).deriv
  have h₂ : deriv G =ᵐ[seg a b] g := by
    filter_upwards [in_seg,ae_restrict_of_ae hj.ae_hasDerivAt_integral] with x hx hd
    exact (hd (by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self hx) a left_mem_uIcc).deriv
  have h := (hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).integral_mul_deriv_eq_deriv_mul
    (hj.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  rw [← segI hab,← segI hab,← segI hab,← segI hab,intervalIntegral.integral_same,zero_mul,sub_zero] at h
  have e₁ : (fun x => f x*G x) =ᵐ[seg a b] fun x => deriv F x * G x :=
    h₁.mono fun x hx => congrArg (· * G x) hx.symm
  have e₂ : (fun x => F x*g x) =ᵐ[seg a b] fun x => F x*deriv G x :=
    h₂.mono fun x hx => congrArg (F x * ·) hx.symm
  rw [integral_congr_ae e₁,integral_congr_ae e₂];exact h

lemma by_parts (hab : a ≤ b) (hf : Integrable f (seg a b))
    (hg : Integrable g (seg a b)) (hu : ∀ x ∈ Icc a b, u x-u a = ∫ t in a..x, f t)
    (hv : ∀ x ∈ Icc a b, v a-v x = ∫ t in a..x, g t)
    (hvf : Integrable (fun x => f x*v x) (seg a b))
    (hug : Integrable (fun x => u x*g x) (seg a b)) :
    (∫ x, f x*v x ∂seg a b) = u b*v b-u a*v a+(∫ x, u x*g x ∂seg a b) := by
  have h := parts_primitive hab hf hg
  have e₁ : (fun x => f x * (∫ t in a..x, g t)) =ᵐ[seg a b] fun x => v a*f x-f x*v x := by
    filter_upwards [in_seg] with x hx
    rw [← hv x (Ioo_subset_Icc_self hx)];ring
  have e₂ : (fun x => (∫ t in a..x, f t) * g x) =ᵐ[seg a b] fun x => u x*g x-u a*g x := by
    filter_upwards [in_seg] with x hx
    rw [← hu x (Ioo_subset_Icc_self hx)];ring
  rw [integral_congr_ae e₁,integral_congr_ae e₂,integral_sub (hf.const_mul _) hvf,
    integral_sub hug (hg.const_mul _),integral_const_mul,integral_const_mul,
    segI hab f,segI hab g,← hu _ (right_mem_Icc.mpr hab),← hv _ (right_mem_Icc.mpr hab)] at h
  linarith only [h]

end
end SN

/-! ## Transfer of the derivative to the active intervals -/

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace


variable {μ ν : Measure ℝ} {f g : ℝ → ℝ} {T : ℝ → ℝ → ℝ}

abbrev HS (T : ℝ → ℝ → ℝ) (μ ν : Measure ℝ) :=
  MemLp (Function.uncurry T) 2 (μ.prod ν)
def act (ν : Measure ℝ) (T : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  ∫ y, T x y*f y ∂ν

lemma hs_of_bound [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : Measurable (Function.uncurry T)) (h : ∀ x, MemLp (T x) 2 ν)
    {C : ℝ} (hb : ∀ x, (∫ y, T x y^2 ∂ν) ≤ C) : HS T μ ν := by
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr ?_
  have ht : AEStronglyMeasurable (fun x => (Function.uncurry T x)^2) (μ.prod ν) :=
    (hm.pow_const _).aestronglyMeasurable
  apply (integrable_prod_iff ht).mpr
  refine ⟨Eventually.of_forall (fun x => (h x).integrable_sq),?_⟩
  apply (integrable_const C).mono' (ht.norm.integral_prod_right')
  filter_upwards with x
  simp only [Function.uncurry,Real.norm_eq_abs,show ∀ z : ℝ, |z^2| = z^2 from fun _ => abs_of_nonneg (sq_nonneg _)]
  rw [abs_of_nonneg (integral_nonneg (fun y => sq_nonneg (T x y)))]
  exact hb x

lemma hs_add (h : HS T μ ν) {S : ℝ → ℝ → ℝ} (h' : HS S μ ν) :
    HS (fun x y => T x y + S x y) μ ν := h.add h'
lemma hs_sub (h : HS T μ ν) {S : ℝ → ℝ → ℝ} (h' : HS S μ ν) :
    HS (fun x y => T x y - S x y) μ ν := h.sub h'

section
variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

lemma hs_prod (h : HS T μ ν) (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) :
    Integrable (Function.uncurry (fun x y => T x y*g y*f x)) (μ.prod ν) := by
  have hm : MemLp (fun z : ℝ × ℝ => f z.1*g z.2) 2 (μ.prod ν) := by
    apply (memLp_two_iff_integrable_sq
      ((hf.comp_fst _).aestronglyMeasurable.mul (hg.comp_snd _).aestronglyMeasurable)).mpr
    simp only [Pi.mul_apply,mul_pow]
    exact hf.integrable_sq.mul_prod hg.integrable_sq
  have he : Function.uncurry (fun x y => T x y*g y*f x) =
      (Function.uncurry T) * (fun z : ℝ × ℝ => f z.1*g z.2) := by
    funext z; simp only [Function.uncurry,Pi.mul_apply];ring
  rw [he];exact h.integrable_mul hm

lemma hs_pair (h : HS T μ ν) (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) :
    Integrable (fun x => act ν T g x * f x) μ := by
  have ht := (hs_prod h hf hg).integral_prod_left
  simpa only [Function.uncurry,integral_mul_const,act] using ht

lemma hs_integrable (h : HS T μ ν) (hg : MemLp g 2 ν) : Integrable (act ν T g) μ := by
  simpa only [mul_one] using hs_pair h (memLp_const 1) hg

lemma hs_flip (h : HS T μ ν) (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) :
    (∫ x, act ν T g x*f x ∂μ) = ∫ y, act μ (fun y x => T x y) f y*g y ∂ν := by
  have he := integral_integral_swap (hs_prod h hf hg)
  simp_rw [mul_right_comm (T _ _) (g _) (f _)] at he
  simpa only [← integral_mul_const, act,mul_right_comm (T _ _) (g _) (f _)] using he

lemma hs_sym (h : HS T μ μ) (hs : ∀ x y, T x y=T y x)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, act μ T g x*f x ∂μ) = ∫ y, act μ T f y*g y ∂μ := by
  rw [hs_flip h hf hg]
  have he : (fun y x => T x y) = T := funext fun y => funext fun x => hs x y
  rw [he]

lemma hs_initial (h : HS T μ ν) (hg : MemLp g 2 ν) :
    (∫ x, act ν T g x ∂μ) = ∫ y, (∫ x, T x y ∂μ)*g y ∂ν := by
  simpa only [act,mul_one] using hs_flip h (memLp_const 1) hg

end


lemma Ksq_bound (x : ℝ) :
    (∫ y, K (x-y)^2 ∂hemi) ≤ ∫ y, K y^2 ∂circ := by
  rw [← circ_sub (per_sq Kper) x]
  apply setIntegral_mono_set (minusLp Kper KL x).integrable_sq
    (Eventually.of_forall (fun y => sq_nonneg _))
  exact Eventually.of_forall (fun _ hx => Ioc_subset_Ioc le_rfl
    (show π ≤ 2*π by linarith [pi_pos]) hx)

lemma hsK {v : ℝ → ℝ} (hv : Measurable v) [IsFiniteMeasure μ] :
    HS (fun x y => K (v x - y)) μ hemi := by
  exact hs_of_bound (Kmeas.comp ((hv.comp measurable_fst).sub measurable_snd))
    (fun x => toHemi (minusLp Kper KL (v x))) (fun x => Ksq_bound (v x))

lemma hsKplus {v : ℝ → ℝ} (hv : Measurable v) [IsFiniteMeasure μ] :
    HS (fun x y => K (v x + y)) μ hemi := by
  have he (x y : ℝ) : K (v x+y) = K (-v x-y) := by rw [← neg_add', Kneg]
  simp_rw [he]
  exact hsK hv.neg

lemma hsD : HS D hemi hemi := hs_sub (hsK measurable_id) (hsKplus measurable_id)
lemma hsNker : HS Nker hemi hemi := hs_add (hsK measurable_id) (hsKplus measurable_id)

lemma sub_hemi {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ π) : seg a b ≤ hemi :=
  Measure.restrict_mono (Ioc_subset_Ioc ha hb) le_rfl

lemma hsD_seg {a b l r : ℝ} (ha : 0 ≤ a) (hb : b ≤ π) (hl : 0 ≤ l) (hr : r ≤ π) :
    HS D (seg a b) (seg l r) :=
  hsD.mono_measure (Measure.prod_mono (sub_hemi ha hb) (sub_hemi hl hr))

lemma hsD_cross {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ π) :
    HS D hemi (seg a b) :=
  hsD.mono_measure (Measure.prod_mono le_rfl (sub_hemi ha hb))

end
end SN

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace


def FK (x : ℝ) := ∫ t in (0:ℝ)..x, K t
lemma Kint (x y) : IntervalIntegrable K volume x y := per_int Kper (int_two KL) x y
lemma Kdiff (x y) : (∫ t in x..y, K t) = FK y - FK x := by
  rw [eq_sub_iff_add_eq,add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals (Kint _ _) (Kint _ _)
lemma FKc : Continuous FK := intervalIntegral.continuous_primitive Kint _

def PD (x y z : ℝ) := FK (y-z) - FK (x-z) - (FK (y+z) - FK (x+z))

lemma PDc (x y : ℝ) : Continuous (PD x y) := by
  have h := FKc;unfold PD;fun_prop

lemma PDint {x y : ℝ} (hxy : x ≤ y) (z : ℝ) :
    (∫ v, D v z ∂seg x y) = PD x y z := by
  have ha : IntervalIntegrable (fun v => K (v-z)) volume x y := by
    simpa using (Kint (x-z) (y-z)).comp_sub_right z
  have hb : IntervalIntegrable (fun v => K (v+z)) volume x y := by
    simpa using (Kint (x+z) (y+z)).comp_add_right z
  rw [segI hxy]
  simp only [D,intervalIntegral.integral_sub ha hb,intervalIntegral.integral_comp_sub_right K,
    intervalIntegral.integral_comp_add_right K,Kdiff,PD]

lemma PDder (x y l r : ℝ) :
    PD x y r-PD x y l = ∫ t in l..r, Nker x t-Nker y t := by
  have ha (c : ℝ) : IntervalIntegrable (fun v => K (c-v)) volume l r :=
    per_int (per_sub Kper c) (int_two (minusLp Kper KL _)) _ _
  have hb (c : ℝ) : IntervalIntegrable (fun v => K (c+v)) volume l r :=
    per_int (per_add Kper c) (int_two (plusLp Kper KL _)) _ _
  have hi (c : ℝ) : IntervalIntegrable (Nker c) volume l r := (ha c).add (hb c)
  rw [intervalIntegral.integral_sub (hi _) (hi _)]
  simp only [Nker,intervalIntegral.integral_add (ha _) (hb _),
    intervalIntegral.integral_comp_sub_left K,intervalIntegral.integral_comp_add_left K,Kdiff,PD]
  ring

lemma PDzero (x y : ℝ) : PD x y 0 = 0 := by simp [PD]
lemma PDpi {x y : ℝ} (hxy : x ≤ y) : PD x y π = 0 := by
  rw [← PDint hxy]
  have he (v : ℝ) : D v π = 0 := by
    rw [D, show v+π = v-π+2*π by ring,Kper,sub_self]
  simp [he]

variable {u z : ℝ → ℝ}
def Slope (u z : ℝ → ℝ) : Prop :=
  ∀ l r, 0 ≤ l → l ≤ r → r ≤ π → (∫ x, z x ∂seg l r) = u l-u r

lemma transfer (hu : Continuous u) (hz : MemLp z 2 hemi) (hs : Slope u z)
    {l r x y : ℝ} (hl : 0 ≤ l) (hr : r ≤ π) (hlr : l ≤ r)
    (hx : 0 ≤ x) (hy : y ≤ π) (hxy : x ≤ y) :
    (∫ v, Nker x v*u v ∂seg l r) - (∫ v, Nker y v*u v ∂seg l r) =
      PD x y r*u r-PD x y l*u l+(∫ v, act (seg l r) D z v ∂seg x y) := by
  have hD := hsD_seg hx hy hl hr
  have hn (v) := (NkerL v).mono_measure (sub_hemi hl hr)
  have h₁ : MemLp (fun v => Nker x v - Nker y v) 2 (seg l r) := (hn x).sub (hn y)
  have h₂ := hz.mono_measure (sub_hemi hl hr)
  rw [hs_initial hD h₂,← integral_sub (intPair (hn x) (contLp hu)) (intPair (hn y) (contLp hu))]
  simp_rw [PDint hxy,← sub_mul]
  refine by_parts hlr (int_two h₁) (int_two h₂) (fun t _ => PDder _ _ _ _)
    (fun t ht => ?_) (intPair h₁ (contLp hu)) (intPair (contLp (PDc x y)) h₂)
  rw [← segI ht.1,hs l t hl ht.1 (ht.2.trans hr)]


lemma transfer_eq {l j L a t : ℝ} (hl : 0 < l) (hj : j < π) (ho : l ≤ j)
    (hu : Continuous u) (hz : MemLp z 2 hemi) (hs : Slope u z)
    (ht : u l = t) (hb : u j = -t)
    (he : ∀ x, L*u x+a = (∫ y, Nker x y*u y ∂seg 0 l) + (∫ y, Nker x y*u y ∂seg j π)) :
    ∀ᵐ x ∂hemi, L*z x =
      act (seg 0 l) D z x + act (seg j π) D z x + t*(D l x+D j x) := by
  have h₁ := hs_integrable (hsD_cross le_rfl (ho.trans hj.le))
      (hz.mono_measure (sub_hemi le_rfl (ho.trans hj.le)))
  have h₂ := hs_integrable (hsD_cross (hl.le.trans ho) le_rfl)
      (hz.mono_measure (sub_hemi (hl.le.trans ho) le_rfl))
  have h₃ : Integrable (fun x => D l x + D j x) hemi := (int_two (DL l)).add (int_two (DL j))
  have h₄ : Integrable (fun x => act (seg 0 l) D z x + act (seg j π) D z x) hemi := h₁.add h₂
  apply primitive_eq pi_pos.le ((int_two hz).const_mul _) (h₄.add (h₃.const_mul _))
  intro x y hx hxy hy
  simp only [Pi.add_apply]
  have hmu := sub_hemi hx hy
  have hf (v : ℝ) : (∫ q, D v q ∂seg x y) = PD x y v := by
    rw [← PDint hxy]; exact integral_congr_ae (Eventually.of_forall fun q => Dsym v q)
  rw [integral_const_mul,hs _ _ hx hxy hy,
    integral_add (h₄.mono_measure hmu) ((h₃.const_mul _).mono_measure hmu),
    integral_add (h₁.mono_measure hmu) (h₂.mono_measure hmu),
    integral_const_mul,integral_add ((int_two (DL l)).mono_measure hmu) ((int_two (DL j)).mono_measure hmu),
    hf l,hf j]
  have hc := transfer hu hz hs le_rfl (ho.trans hj.le) hl.le hx hy hxy
  have hd := transfer hu hz hs (hl.le.trans ho) le_rfl hj.le hx hy hxy
  rw [PDzero,ht] at hc
  rw [PDpi hxy,hb] at hd
  linarith only [hc,hd,he x,he y]

lemma Ends.slope {w f : ℝ → ℝ} {p l j a t : ℝ} (h : Ends w f u p a t l j) :
    ∃ z : ℝ → ℝ, MemLp z 2 hemi ∧ Slope (fun x => u (p+x)) z := by
  obtain ⟨v,hv,he⟩ := Vder (plusLp h.pf h.hf p)
  refine ⟨fun x => (Q f)⁻¹*v x,(toHemi hv).const_mul _,?_⟩
  intro x y hx hxy hy
  rw [integral_const_mul,he x y hx hxy (by linarith [pi_pos]),V_add h.pf h.hf,
    V_add h.pf h.hf,h.fit.eq,h.fit.eq,add_sub_add_right_eq_sub,← mul_sub,inv_mul_cancel_left₀ h.pos.ne']

end
end SN

/-! ## Reflection in the middle of the inactive interval -/

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace


variable {l j t L : ℝ} {u z : ℝ → ℝ}

lemma segMinus (v : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    (∫ x, v (c-x) ∂seg a b) = ∫ y, v y ∂seg (c-b) (c-a) := by
  rw [segI hab,intervalIntegral.integral_comp_sub_left,segI (sub_le_sub_left hab c)]

lemma segRev (v : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    (∫ y, v y ∂seg a b) = ∫ x, v (c-x) ∂seg (c-b) (c-a) := by
  rw [segMinus v (sub_le_sub_left hab _) _,sub_sub_cancel,sub_sub_cancel]

lemma aeRev {P : ℝ → Prop} {a b : ℝ} (c : ℝ)
    (h : ∀ᵐ x ∂seg a b, P x) : ∀ᵐ x ∂seg (c-b) (c-a), P (c-x) := by
  have ht := ae_minus c ((ae_restrict_iff' measurableSet_Ioc).mp h)
  filter_upwards [in_seg,ae_restrict_of_ae ht] with x hx he
  exact he ⟨by linarith [hx.2],by linarith [hx.1]⟩

lemma seg_split {v : ℝ → ℝ} {a b c : ℝ} (h : a ≤ b) (h' : b ≤ c)
    (hv : Integrable v (seg a c)) :
    (∫ y, v y ∂seg a c) = (∫ y, v y ∂seg a b) + ∫ y, v y ∂seg b c := by
  rw [segI (h.trans h'), segI h, segI h']
  exact (intervalIntegral.integral_add_adjacent_intervals
    ((segInt h).mp (hv.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc le_rfl h') le_rfl)))
    ((segInt h').mp (hv.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc h le_rfl) le_rfl)))).symm

lemma Dpi (x y : ℝ) : D (π-x) (π-y) = D x y := by
  rw [D,D,show π-x-(π-y)=-(x-y) by ring,show π-x+(π-y)=-(x+y)+2*π by ring,Kneg,Kper,Kneg]
lemma Npi (x y : ℝ) : Nker (π-x) (π-y) = Nker x y := by
  rw [Nker,Nker,show π-x-(π-y)=-(x-y) by ring,show π-x+(π-y)=-(x+y)+2*π by ring,Kneg,Kper,Kneg]

structure Wedge (l j L t : ℝ) (u z : ℝ → ℝ) : Prop where
  left : 0 < l
  right : j < π
  ord : l < j
  pos : 0 < L
  tp : 0 < t
  cont : Continuous u
  fall : StrictAntiOn u (Icc 0 π)
  top : u l = t
  bot : u j = -t
  mean : (∫ x, u x ∂seg 0 l)+(∫ x, u x ∂seg j π)=0
  lp : MemLp z 2 hemi
  slope : Slope u z
  der : ∀ᵐ x ∂hemi, L*z x =
    act (seg 0 l) D z x + act (seg j π) D z x + t*(D l x+D j x)

lemma Ends.wedge {w f : ℝ → ℝ} {p a : ℝ} (h : Ends w f u p a t l j) (ht : 0 < t) :
    ∃ z, Wedge l j (Q f) t (fun x => u (p+x)) z := by
  obtain ⟨z,hz,hs⟩ := h.slope
  have hc : Continuous (fun x => u (p+x)) := h.fit.cont.comp (continuous_const.add continuous_id)
  exact ⟨z,h.left,h.right,h.sep ht,h.pos,ht,hc,h.fall,h.top,h.bot,h.mean_eq,hz,hs,
    transfer_eq h.left h.right h.ord hc hz hs h.top h.bot h.eigen⟩

lemma Wedge.nn (h : Wedge l j L t u z) : 0 ≤ᵐ[hemi] z := by
  apply primitive_nn pi_pos.le (int_two h.lp)
  intro x y hx hxy hy
  rw [h.slope _ _ hx hxy hy,sub_nonneg]
  exact h.fall.antitoneOn ⟨hx,hxy.trans hy⟩ ⟨hx.trans hxy,hy⟩ hxy

lemma Wedge.lπ (h : Wedge l j L t u z) : l < π := h.ord.trans h.right
lemma Wedge.j0 (h : Wedge l j L t u z) : 0 < j := h.left.trans h.ord


lemma Wedge.flip (h : Wedge l j L t u z) :
    Wedge (π-j) (π-l) L t (fun x => -u (π-x)) (fun x => z (π-x)) := by
  have hc : Continuous (fun x => -u (π-x)) :=
    (h.cont.comp (continuous_const.sub continuous_id)).neg
  refine ⟨sub_pos.mpr h.right,sub_lt_self _ h.left,sub_lt_sub_left h.ord _,h.pos,h.tp,
    hc,?_,by simp [h.bot],by simp [h.top],?_,?_,?_,?_⟩
  · intro x hx y hy hxy
    apply neg_lt_neg
    exact h.fall ⟨sub_nonneg.mpr hy.2,sub_le_self _ hy.1⟩
      ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩ (sub_lt_sub_left hxy _)
  · rw [integral_neg,integral_neg,segMinus u (sub_pos.mpr h.right).le π,
      segMinus u (sub_lt_self _ h.left).le π,sub_self,sub_zero,sub_sub_cancel,sub_sub_cancel]
    linarith only [h.mean]
  · apply sub_Lp π pi_pos.le
    rw [sub_self,sub_zero];exact h.lp
  · intro x y hx hxy hy
    rw [segMinus z hxy,h.slope _ _ (sub_nonneg.mpr hy) (sub_le_sub_left hxy _)
      (sub_le_self _ hx)];ring
  · have hv := aeRev π h.der
    rw [sub_self,sub_zero] at hv
    filter_upwards [hv] with x hx
    have he {a b : ℝ} (hab : a ≤ b) :
        act (seg a b) D z (π-x) = act (seg (π-b) (π-a)) D (fun y => z (π-y)) x := by
      unfold act
      rw [segRev _ hab π]
      simp only [Dpi]
    rw [he h.left.le,he h.right.le,sub_zero,sub_self] at hx
    rw [hx,show D (π-j) x=D j (π-x) by simpa only [sub_sub_cancel] using Dpi j (π-x),
      show D (π-l) x=D l (π-x) by simpa only [sub_sub_cancel] using Dpi l (π-x)]
    ring

end
end SN

/-! ## Kernel inequalities for reflection -/

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace


variable {x y b s : ℝ}

lemma sin_chord (hx : x ∈ Ioo 0 π) (hy : y ∈ Ioo 0 π) :
    sin ((x+y)/2)^2 = sin ((x-y)/2)^2 + sin x*sin y := by
  have he (z : ℝ) : 2*sin (z/2)^2 = 1-cos z := by
    have hh := cos_two_mul' (z/2)
    rw [mul_div_cancel₀ _ two_ne_zero] at hh
    linarith [sin_sq_add_cos_sq (z/2)]
  have h₁ := he (x+y)
  have h₂ := he (x-y)
  rw [cos_add] at h₁
  rw [cos_sub] at h₂
  linarith

lemma sin_diff_pos (hx : x ∈ Ioo 0 π) (hy : y ∈ Ioo 0 π) (hne : x ≠ y) :
    0 < |sin ((x-y)/2)| := by
  rcases lt_or_gt_of_ne hne with h'|h'
  · rw [← abs_neg,← sin_neg]
    exact abs_pos.mpr (sin_pos_of_pos_of_lt_pi (by linarith)
      (by linarith [hx.1,hy.2])).ne'
  exact abs_pos.mpr (sin_pos_of_pos_of_lt_pi (by linarith)
    (by linarith [hx.2,hy.1])).ne'

lemma sin_mean_pos (hx : x ∈ Ioo 0 π) (hy : y ∈ Ioo 0 π) :
    0 < sin ((x+y)/2) :=
  sin_pos_of_pos_of_lt_pi (by linarith [hx.1,hy.1]) (by linarith [hx.2,hy.2])

lemma Ksum (hx : x ∈ Ioo 0 π) (hy : y ∈ Ioo 0 π) :
    K (x+y) = -log (2*sin ((x+y)/2)) := by
  rw [K,abs_of_pos (sin_mean_pos hx hy)]

lemma Dlog (hx : x ∈ Ioo 0 π) (hy : y ∈ Ioo 0 π) (hne : x ≠ y) :
    D x y = log (sin ((x+y)/2)/|sin ((x-y)/2)|) := by
  have h₁ := sin_diff_pos hx hy hne
  have h₂ := sin_mean_pos hx hy
  rw [D,Ksum hx hy,K,log_mul two_ne_zero h₁.ne',log_mul two_ne_zero h₂.ne',
    log_div h₂.ne' h₁.ne'];ring

lemma sin_compare (hb : b ∈ Ioo 0 π) (hx : x ∈ Ioo 0 π) (h : b ≤ x) (hh : π ≤ b+x) :
    sin x ≤ sin b := by
  by_cases h' : b ≤ π/2
  · rw [← sin_pi_sub x]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.2,pi_pos]) h' (by linarith)
  rw [← sin_pi_sub x,← sin_pi_sub b]
  exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.2,pi_pos]) (by linarith) (by linarith)

lemma Dnear (hb : b ∈ Ioo 0 π) (hx : x ∈ Ioo 0 π) (hy : y ∈ Ioo 0 π)
    (h : b ≤ x) (hh : π ≤ b+x) (hy' : y < x) (hc : 2*y ≤ b+x) (hn : b ≠ y) :
    D x y ≤ D b y := by
  have hs := sin_compare hb hx h hh
  have hd : |sin ((b-y)/2)| ≤ |sin ((x-y)/2)| := by
    rw [abs_of_pos (show 0 < sin ((x-y)/2) from
      sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hy.1,hx.2,pi_pos])), abs_le]
    have hp := sin_le_sin_of_le_of_le_pi_div_two (x := (b-y)/2) (y := (x-y)/2)
      (by linarith [hb.1,hy.2]) (by linarith [hx.2,hy.1]) (by linarith)
    have hm := sin_le_sin_of_le_of_le_pi_div_two (x := -((b-y)/2)) (y := (x-y)/2)
      (by linarith [hb.2,hy.1]) (by linarith [hx.2,hy.1]) (by linarith)
    rw [sin_neg] at hm
    exact ⟨by linarith,hp⟩
  have h₁ := sin_diff_pos hx hy hy'.ne'
  have h₂ := sin_diff_pos hb hy hn
  have h₃ := sin_mean_pos hx hy
  have h₄ := sin_mean_pos hb hy
  rw [Dlog hx hy hy'.ne',Dlog hb hy hn]
  apply log_le_log (div_pos h₃ h₁)
  apply (sq_le_sq₀ (div_pos h₃ h₁).le (div_pos h₄ h₂).le).mp
  rw [div_pow,div_pow,sin_chord hx hy,sin_chord hb hy,add_div,add_div,sq_abs,sq_abs,
    div_self (sq_pos_of_pos h₁ |>.ne' |> fun h => by rwa [sq_abs] at h),
    div_self (sq_pos_of_pos h₂ |>.ne' |> fun h => by rwa [sq_abs] at h)]
  have hsy := sin_pos_of_pos_of_lt_pi hy.1 hy.2
  have hsx := sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have hs' := sq_le_sq₀ h₂.le h₁.le |>.mpr hd
  rw [sq_abs,sq_abs] at hs'
  exact add_le_add_right (div_le_div₀ (mul_nonneg (hsx.le.trans hs) hsy.le)
    (mul_le_mul_of_nonneg_right hs hsy.le) (by simpa only [sq_abs] using sq_pos_of_pos h₂) hs') _


lemma pair_sin (x y s : ℝ) :
    sin ((s-x+(s-y))/2)*sin ((s-x+y)/2) -
      sin ((x+(s-y))/2)*sin ((x+y)/2) = -sin s * sin (x-s/2) := by
  have h₁ := two_mul_sin_mul_sin ((s-x+(s-y))/2) ((s-x+y)/2)
  have h₂ := two_mul_sin_mul_sin ((x+(s-y))/2) ((x+y)/2)
  rw [show (s-x+(s-y))/2-(s-x+y)/2 = s/2-y by ring,
    show (s-x+(s-y))/2+(s-x+y)/2 = s-(x-s/2) by ring,cos_sub s (x-s/2)] at h₁
  rw [show (x+(s-y))/2-(x+y)/2 = s/2-y by ring,
    show (x+(s-y))/2+(x+y)/2 = s+(x-s/2) by ring,cos_add s (x-s/2)] at h₂
  linarith only [h₁,h₂]

lemma Dpairs (hs : π ≤ s) (hx : x ∈ Ioo 0 π) (hy : y ∈ Ioo 0 π)
    (hx' : s-x ∈ Ioo 0 π) (hy' : s-y ∈ Ioo 0 π) (hl : s ≤ 2*x) :
    D x (s-y) + D x y ≤ D (s-x) (s-y) + D (s-x) y := by
  have hh : sin s ≤ 0 := by
    rw [← Real.sin_periodic.sub_eq s]
    exact sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hx.2,hx'.2]) (by linarith)
  have hd : 0 ≤ sin (x-s/2) := sin_nonneg_of_nonneg_of_le_pi (by linarith)
    (by linarith [hx.2,pi_pos])
  have h1 := mul_pos two_pos (sin_mean_pos hx hy')
  have h2 := mul_pos two_pos (sin_mean_pos hx hy)
  have h3 := mul_pos two_pos (sin_mean_pos hx' hy')
  have h4 := mul_pos two_pos (sin_mean_pos hx' hy)
  have hcmp := log_le_log (mul_pos h1 h2)
    (show 2*sin ((x+(s-y))/2)*(2*sin ((x+y)/2)) ≤
      2*sin ((s-x+(s-y))/2)*(2*sin ((s-x+y)/2)) by
      linarith only [pair_sin x y s,mul_nonneg (neg_nonneg.mpr hh) hd])
  rw [log_mul h1.ne' h2.ne',log_mul h3.ne' h4.ne'] at hcmp
  unfold D
  rw [Ksum hx hy',Ksum hx hy,Ksum hx' hy',Ksum hx' hy,
    show s-x-(s-y)=-(x-y) by ring,Kneg,
    show s-x-y=-(x-(s-y)) by ring,Kneg]
  linarith only [hcmp]

end
end SN

/-! ## Eliminating the negative part by a positive comparison function -/

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace


variable {T : ℝ → ℝ → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
  {z w : ℝ → ℝ} {L : ℝ}

lemma schur_strict (ht : HS T μ μ) (hs : ∀ x y, T x y=T y x)
    (hz : MemLp z 2 μ) (hn : 0 ≤ᵐ[μ] z) (hu : ∀ᵐ x ∂μ, act μ T z x < L*z x)
    (hw : MemLp w 2 μ) (hp : 0 ≤ᵐ[μ] w) (he : ∀ᵐ x ∂μ, L*w x ≤ act μ T w x) :
    w =ᵐ[μ] 0 := by
  have hi : (fun x => act μ T z x*w x) =ᵐ[μ] (fun x => act μ T w x*z x) := by
    apply eq_from_int (hs_pair ht hw hz) (hs_pair ht hz hw) _ (hs_sym ht hs hw hz).ge
    filter_upwards [hn,hp,hu,he] with x hx hy ha hb
    calc
      _ ≤ L*z x*w x := mul_le_mul_of_nonneg_right ha.le hy
      _ = L*w x*z x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hb hx
  filter_upwards [hi,hn,hp,hu,he] with x hi' hx hy ha hb
  change w x = 0
  apply le_antisymm _ hy
  by_contra! h
  have ht' := mul_lt_mul_of_pos_right ha h
  rw [mul_right_comm,hi'] at ht'
  exact ht'.not_ge (mul_le_mul_of_nonneg_right hb hx)

def excess (f g : ℝ → ℝ) (x : ℝ) := max (f x-g x) 0
lemma exLp {f g : ℝ → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    MemLp (excess f g) 2 μ := (hf.sub hg).sup (memLp_const 0)

lemma schur_order {f g : ℝ → ℝ} (ht : HS T μ μ) (hs : ∀ x y, T x y=T y x)
    (hz : MemLp z 2 μ) (hn : 0 ≤ᵐ[μ] z) (hu : ∀ᵐ x ∂μ, act μ T z x < L*z x)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (he : ∀ᵐ x ∂μ, L*(f x-g x) ≤ act μ T (excess f g) x)
    (hp : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, 0 ≤ T x y) : f ≤ᵐ[μ] g := by
  have hv : ∀ᵐ x ∂μ, L*excess f g x ≤ act μ T (excess f g) x := by
    filter_upwards [he,hp] with x hx hy
    by_cases h : 0 ≤ f x-g x
    · rwa [excess,max_eq_left h]
    rw [excess,max_eq_right (le_of_not_ge h),mul_zero]
    exact integral_nonneg_of_ae (hy.mono fun _ hh => mul_nonneg hh (le_max_right _ _))
  have hm := schur_strict ht hs hz hn hu (exLp hf hg)
    (Eventually.of_forall fun _ => le_max_right _ _) hv
  exact hm.mono fun x hx => sub_nonpos.mp ((le_max_left _ _).trans_eq hx)

end
end SN

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace


variable {l j t L : ℝ} {u z : ℝ → ℝ}

def tailL (l j : ℝ) := l+j-π
def leftM (l j : ℝ) := seg (tailL l j) l
def refZ (l j : ℝ) (z : ℝ → ℝ) (x : ℝ) := z (l+j-x)

lemma Dm {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ π) :
    ∀ᵐ x ∂seg a b, ∀ᵐ y ∂seg a b, 0 ≤ D x y := by
  have hsub : Ioc a b ⊆ Ioc 0 π := Ioc_subset_Ioc ha hb
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub in_seg] with x hx
  exact (ae_restrict_of_ae_restrict_of_subset hsub (Dae hx)).mono fun _ h => h.le

lemma Drow {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ π) (x : ℝ) :
    MemLp (D x) 2 (seg a b) := (DL x).mono_measure (sub_hemi ha hb)

lemma Dval {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ π) (hz : MemLp z 2 hemi) (x : ℝ) :
    Integrable (fun y => D x y*z y) (seg a b) :=
  intPair (Drow ha hb x) (hz.mono_measure (sub_hemi ha hb))

lemma Dact_nn {a b x : ℝ} (ha : 0 ≤ a) (hb : b ≤ π) (hx : x ∈ Ioo 0 π)
    (hz : 0 ≤ᵐ[hemi] z) : 0 ≤ act (seg a b) D z x := by
  apply integral_nonneg_of_ae
  exact ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc ha hb)
    (((Dae hx).and hz).mono fun y hy => mul_nonneg hy.1.le hy.2)

lemma Wedge.strict (h : Wedge l j L t u z) :
    ∀ᵐ x ∂hemi, act (seg 0 l) D z x < L*z x := by
  filter_upwards [in_seg,h.der,Dae (x := l) ⟨h.left,h.lπ⟩,Dae (x := j) ⟨h.j0,h.right⟩]
    with x hx he ha hb
  rw [he]
  exact lt_add_of_le_of_pos (le_add_of_nonneg_right
    (Dact_nn h.j0.le le_rfl hx h.nn)) (mul_pos h.tp (add_pos ha hb))

lemma Wedge.length (h : Wedge l j L t u z) : tailL l j < l := by
  unfold tailL;linarith [h.right]

lemma Wedge.trim (h : Wedge l j L t u z) (h0 : 0 ≤ tailL l j) :
    ∀ᵐ x ∂leftM l j, act (leftM l j) D z x < L*z x := by
  have hsub : Ioc (tailL l j) l ⊆ Ioc 0 π := Ioc_subset_Ioc h0 h.lπ.le
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (in_seg.and h.strict)]
    with x hx
  apply lt_of_le_of_lt _ hx.2
  unfold act leftM
  rw [seg_split h0 h.length.le (Dval le_rfl h.lπ.le h.lp x)]
  exact le_add_of_nonneg_left (Dact_nn le_rfl (h.length.trans h.lπ).le hx.1 h.nn)

lemma ref_Lp (h : Wedge l j L t u z) : MemLp (refZ l j z) 2 (leftM l j) := by
  apply sub_Lp (l+j) h.length.le
  rw [show l+j-l=j by ring,show l+j-tailL l j=π by unfold tailL;ring]
  exact h.lp.mono_measure (sub_hemi h.j0.le le_rfl)

lemma ref_ae {P : ℝ → Prop} (hj : 0 ≤ j) (h : ∀ᵐ x ∂hemi, P x) :
    ∀ᵐ x ∂leftM l j, P (l+j-x) := by
  have hs := aeRev (l+j) (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hj le_rfl) h)
  rw [show l+j-j=l by ring] at hs
  exact hs

lemma ref_act (h : Wedge l j L t u z) (x : ℝ) :
    act (seg j π) D z x =
    ∫ y, D x (l+j-y)*refZ l j z y ∂leftM l j := by
  unfold act; rw [segRev _ h.right.le (l+j),show l+j-j=l by ring];rfl

lemma ref_int (h : Wedge l j L t u z) (x : ℝ) :
    Integrable (fun y => D x (l+j-y)*refZ l j z y) (leftM l j) := by
  have ha : MemLp (fun y => D x (l+j-y)) 2 (leftM l j) := by
    apply sub_Lp _ h.length.le
    rw [show l+j-l=j by ring,show l+j-tailL l j=π by unfold tailL;ring]
    exact Drow h.j0.le le_rfl x
  exact intPair ha (ref_Lp h)

end
end SN

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace


variable {l j t L : ℝ} {u z : ℝ → ℝ}

lemma comp_alg {a b c d p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ c) (hc : c ≤ a)
    (hs : c+d ≤ a+b) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    c*p+d*q ≤ a*p+b*q+a*max (q-p) 0 := by
  rcases le_total q p with h|h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    nlinarith only [mul_le_mul_of_nonneg_right hs hq,
      mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr h)]
  rw [max_eq_left (sub_nonneg.mpr h)]
  nlinarith only [mul_le_mul_of_nonneg_right hs hq,
    mul_le_mul_of_nonneg_left h hb]

lemma Wedge.refl_side (h : Wedge l j L t u z) (h0 : 0 ≤ tailL l j)
    {x : ℝ} (hx : x ∈ Ioo (tailL l j) l) :
    x ∈ Ioo 0 π ∧ l+j-x ∈ Ioo 0 π ∧ x < l+j-x := by
  unfold tailL at *
  exact ⟨⟨by linarith [hx.1],by linarith [hx.2,h.lπ]⟩,
    ⟨by linarith [hx.2,h.j0],by linarith [hx.1]⟩,by linarith [h.ord,hx.2]⟩

lemma Wedge.outer (h : Wedge l j L t u z) (h0 : 0 ≤ tailL l j)
    {x : ℝ} (hx : x ∈ Ioo (tailL l j) l) :
    act (seg 0 (tailL l j)) D z (l+j-x) ≤ act (seg 0 (tailL l j)) D z x := by
  obtain ⟨hx₁,hx₂,hx₃⟩ := h.refl_side h0 hx
  have hj := (h.length.trans h.lπ).le
  apply integral_mono_ae (Dval le_rfl hj h.lp _) (Dval le_rfl hj h.lp _)
  filter_upwards [in_seg, ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Ioc le_rfl hj) h.nn] with y hy hz
  have hs : π ≤ l+j := sub_nonneg.mp h0
  apply mul_le_mul_of_nonneg_right _ hz
  have hl := hy.2.trans hx.1
  exact Dnear hx₁ hx₂ ⟨hy.1,hy.2.trans_le hj⟩ hx₃.le (by linarith) (hl.trans hx₃)
    (by linarith) hl.ne'

lemma Wedge.inner (h : Wedge l j L t u z) (h0 : 0 ≤ tailL l j)
    {x : ℝ} (hx : x ∈ Ioo (tailL l j) l) :
    act (leftM l j) D z (l+j-x) + act (seg j π) D z (l+j-x) ≤
      act (leftM l j) D z x + act (seg j π) D z x +
        act (leftM l j) D (excess (refZ l j z) z) x := by
  let X := l+j-x
  have hh := h.lp.mono_measure (sub_hemi h0 h.lπ.le)
  have hi (v : ℝ) : Integrable (fun y => D v y*z y + D v (l+j-y)*refZ l j z y)
      (seg (tailL l j) l) := (Dval h0 h.lπ.le h.lp _).add (ref_int h v)
  have hv := intPair (Drow h0 h.lπ.le x) (exLp (ref_Lp h) hh)
  rw [ref_act h,ref_act h]
  unfold act leftM
  rw [← integral_add (Dval h0 h.lπ.le h.lp _) (ref_int h _),
    ← integral_add (Dval h0 h.lπ.le h.lp _) (ref_int h _),
    ← integral_add (hi _) hv]
  apply integral_mono_ae (hi _) ((hi _).add hv)
  filter_upwards [in_seg,off_atom x,ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc h0 h.lπ.le)
    h.nn, ref_ae (l := l) h.j0.le h.nn] with y hy hn hz hr
  obtain ⟨hx₁,hx₂,hx₃⟩ := h.refl_side h0 hx
  obtain ⟨hy₁,hy₂,hy₃⟩ := h.refl_side h0 hy
  have hs : π ≤ l+j := sub_nonneg.mp h0
  have hxy : y < X := by unfold X; linarith [hx.2,hy.2,h.ord]
  have hc := Dnear hx₁ hx₂ hy₁ hx₃.le (by linarith) hxy (by linarith [hy.2,h.ord]) hn.symm
  have hk := Dpairs (x := l+j-x) (y := l+j-y) hs hx₂ hy₂
    (by rwa [sub_sub_cancel]) (by rwa [sub_sub_cancel]) (by linarith)
  rw [sub_sub_cancel,sub_sub_cancel] at hk
  exact comp_alg (Dpos hx₁ hy₁ hn.symm).le (Dpos hx₂ hy₁ hxy.ne').le hc hk hz hr


lemma Wedge.less (h : Wedge l j L t u z) (h0 : 0 ≤ tailL l j) :
    ∀ᵐ x ∂leftM l j, z (l+j-x) ≤ z x := by
  have hsub : Ioc (tailL l j) l ⊆ Ioc 0 π := Ioc_subset_Ioc h0 h.lπ.le
  apply schur_order (hsD_seg h0 h.lπ.le h0 h.lπ.le) Dsym
    (h.lp.mono_measure (sub_hemi h0 h.lπ.le)) (ae_restrict_of_ae_restrict_of_subset hsub h.nn)
    (h.trim h0) (ref_Lp h) (h.lp.mono_measure (sub_hemi h0 h.lπ.le)) _ (Dm h0 h.lπ.le)
  filter_upwards [in_seg,ae_restrict_of_ae_restrict_of_subset hsub h.der,
    ref_ae (l := l) h.j0.le h.der] with x hx hx₁ hx₂
  obtain ⟨hx',hx'',hlt⟩ := h.refl_side h0 hx
  have hs : π ≤ l+j := sub_nonneg.mp h0
  have hp := Dpairs (x := l+j-x) (y := j) hs hx'' ⟨h.j0,h.right⟩
    (by rwa [sub_sub_cancel]) (by rw [add_sub_cancel_right];exact ⟨h.left,h.lπ⟩) (by linarith)
  rw [sub_sub_cancel,add_sub_cancel_right,Dsym _ l,Dsym _ j,Dsym x l,Dsym x j] at hp
  have he (v : ℝ) : act (seg 0 l) D z v =
      act (seg 0 (tailL l j)) D z v + act (leftM l j) D z v :=
    seg_split h0 h.length.le (Dval le_rfl h.lπ.le h.lp v)
  rw [he] at hx₁ hx₂
  change L*(refZ l j z x-z x) ≤ act (leftM l j) D (excess (refZ l j z) z) x
  rw [mul_sub,refZ,hx₂,hx₁]
  linarith only [mul_le_mul_of_nonneg_left hp h.tp.le,h.outer h0 hx,h.inner h0 hx]

lemma Wedge.order_u (h : Wedge l j L t u z) (h0 : 0 ≤ tailL l j) {x : ℝ}
    (hx : x ∈ Icc (tailL l j) l) : 0 ≤ u x + u (l+j-x) := by
  have hv : Ioc x l ⊆ Ioc (tailL l j) l := Ioc_subset_Ioc hx.1 le_rfl
  letI : IsFiniteMeasure (leftM l j) := by unfold leftM; infer_instance
  have hi := integral_mono_ae ((int_two (ref_Lp h)).mono_measure (Measure.restrict_mono hv le_rfl))
    ((int_two h.lp).mono_measure (sub_hemi (h0.trans hx.1) h.lπ.le))
    (ae_restrict_of_ae_restrict_of_subset hv (h.less h0))
  unfold refZ at hi
  rw [segMinus z hx.2,show l+j-l=j by ring,
    h.slope _ _ h.j0.le (by linarith [hx.2]) (by unfold tailL at hx;linarith [hx.1]),
    h.slope _ _ (h0.trans hx.1) hx.2 h.lπ.le,h.bot,h.top] at hi
  linarith

lemma Wedge.length_le (h : Wedge l j L t u z) : l+j ≤ π := by
  by_contra! hh
  have h0 : 0 < tailL l j := sub_pos.mpr hh
  have hi : 0 ≤ ∫ x, u x + u (l+j-x) ∂seg (tailL l j) l :=
    integral_nonneg_of_ae (in_seg.mono fun _ hx => h.order_u h0.le (Ioo_subset_Icc_self hx))
  rw [integral_add (contInt h.cont) (contInt (f := fun x => u (l+j-x))
    (h.cont.comp (continuous_const.sub continuous_id))),segMinus u h.length.le,
    show l+j-l=j by ring,show l+j-tailL l j=π by unfold tailL;ring] at hi
  have ht : 0 < ∫ x, u x ∂seg 0 (tailL l j) := by
    have hn : (∫ _x, t ∂seg 0 (tailL l j)) ≤ ∫ x, u x ∂seg 0 (tailL l j) := by
      apply integral_mono_ae (integrable_const _) (contInt h.cont)
      filter_upwards [in_seg] with x hx
      rw [← h.top]
      exact (h.fall ⟨hx.1.le,hx.2.trans_le (h.length.trans h.lπ).le |>.le⟩
        ⟨h.left.le,h.lπ.le⟩ (hx.2.trans h.length)).le
    rw [segOne h0.le,sub_zero] at hn
    exact (mul_pos h0 h.tp).trans_le hn
  have hm := h.mean
  rw [seg_split h0.le h.length.le (contInt h.cont)] at hm
  linarith only [hi,ht,hm]

theorem Wedge.equal (h : Wedge l j L t u z) : l+j = π :=
  le_antisymm h.length_le (by linarith [h.flip.length_le])


lemma Wedge.rev (h : Wedge l j L t u z) :
    Wedge l j L t (fun x => -u (π-x)) (fun x => z (π-x)) := by
  simpa only [show π-j=l by linarith [h.equal],show π-l=j by linarith [h.equal]] using h.flip

lemma Wedge.symZ (h : Wedge l j L t u z) :
    ∀ᵐ x ∂seg 0 l, z (π-x) = z x := by
  have he : tailL l j = 0 := sub_eq_zero.mpr h.equal
  have h₁ := h.less he.ge
  have h₂ := h.rev.less he.ge
  unfold leftM at h₁ h₂
  rw [he,h.equal] at h₁ h₂
  filter_upwards [h₁,h₂] with x hx hy
  exact le_antisymm hx (by simpa only [sub_sub_cancel] using hy)

lemma Wedge.symU (h : Wedge l j L t u z) {x : ℝ} (hx : x ∈ Icc 0 l) :
    u (π-x) = -u x := by
  have he : tailL l j = 0 := sub_eq_zero.mpr h.equal
  have hx' : x ∈ Icc (tailL l j) l := by rwa [he]
  have h₁ := h.order_u he.ge hx'
  have h₂ := h.rev.order_u he.ge hx'
  rw [h.equal] at h₁ h₂
  rw [sub_sub_cancel] at h₂
  linarith

end
end SN

/-! ## Comparison of profiles at different active lengths -/

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace


def cotlog (x : ℝ) := K x - K (π-x)
lemma cot_even (x : ℝ) : cotlog (-x) = cotlog x := by
  rw [cotlog,cotlog,Kneg,show π - -x = -(π-x)+2*π by ring,Kper,Kneg]
lemma cot_form {x : ℝ} (hx : x ∈ Ioo 0 π) :
    cotlog x = log (cos (x/2)) - log (sin (x/2)) := by
  have hs : 0 < sin (x/2) := sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2,pi_pos])
  have hc : 0 < cos (x/2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos,hx.1],by linarith [hx.2]⟩
  rw [cotlog,Kposform ⟨hx.1,by linarith [hx.2,pi_pos]⟩,
    Kposform ⟨by linarith [hx.2],by linarith [hx.1,pi_pos]⟩,sub_div,
    sin_pi_div_two_sub,log_mul two_ne_zero hs.ne',log_mul two_ne_zero hc.ne']
  ring

lemma cot_deriv {x : ℝ} (hx : x ∈ Ioo 0 π) :
    HasDerivAt cotlog (-1/sin x) x := by
  have hs : 0 < sin (x/2) := sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2,pi_pos])
  have hc : 0 < cos (x/2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos,hx.1],by linarith [hx.2]⟩
  have hh := (hasDerivAt_id' x).div_const 2
  have he : cotlog =ᶠ[𝓝 x] ((fun y => log (cos (y/2))) - (fun y => log (sin (y/2)))) :=
    (eventually_mem_set.mpr (Ioo_mem_nhds hx.1 hx.2)).mono fun _ h => cot_form h
  apply HasDerivAt.congr_of_eventuallyEq _ he
  have ht := (hh.cos.log hc.ne').sub (hh.sin.log hs.ne')
  convert ht using 1
  have hd := sin_two_mul (x/2)
  rw [mul_div_cancel₀ _ two_ne_zero] at hd
  rw [hd]
  field_simp
  nlinarith only [sin_sq_add_cos_sq (x/2)]

lemma ratio_sin {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < π) :
    a/sin a ≤ b/sin b := by
  have hp := ha.trans_le hab
  have h := strictConcaveOn_sin_Icc.concaveOn.2
    (show b ∈ Icc 0 π from ⟨hp.le,hb.le⟩) (left_mem_Icc.mpr pi_pos.le)
    (div_nonneg ha.le hp.le) (sub_nonneg.mpr ((div_le_one hp).mpr hab))
    (add_sub_cancel _ _)
  simp only [smul_eq_mul,mul_zero,add_zero,sin_zero,div_mul_cancel₀ _ hp.ne'] at h
  rw [div_mul_eq_mul_div,div_le_iff₀ hp] at h
  rw [div_le_div_iff₀ (sin_pos_of_pos_of_lt_pi ha (hab.trans_lt hb)) (sin_pos_of_pos_of_lt_pi hp hb)]
  linarith

abbrev Small (l : ℝ) := 0 < l ∧ 2*l < π
def MK (l x y : ℝ) := D (l*x) (l*y) + D (l*x) (π-l*y)

lemma MK_form (l x y : ℝ) :
    MK l x y = cotlog (l*(x-y)) - cotlog (l*(x+y)) := by
  rw [MK,D,D,cotlog,cotlog,mul_sub,mul_add,
    show l*x-(π-l*y) = -(π-(l*x+l*y)) by ring,Kneg,
    show l*x+(π-l*y) = -(π-(l*x-l*y))+2*π by ring,Kper,Kneg];ring

lemma MK_sym (l x y : ℝ) : MK l x y = MK l y x := by
  rw [MK_form,MK_form,← neg_sub y x,mul_neg,cot_even,add_comm x y]

lemma scale_in {x l : ℝ} (hl : Small l) (hx : x ∈ Ioc 0 1) : l*x ∈ Ioo 0 π :=
  ⟨mul_pos hl.1 hx.1, (mul_le_of_le_one_right hl.1.le hx.2).trans_lt (by linarith [hl.1,hl.2])⟩


lemma cot_pair {u v : ℝ} (hu : 0 < u) (hv : v ≤ 2) (huv : u ≤ v) :
    MonotoneOn (fun l => cotlog (l*u)-cotlog (l*v)) (Ioo 0 (π/2)) := by
  have hx {x l : ℝ} (hl : l ∈ Ioo 0 (π/2)) (ha : 0 < x) (hb : x ≤ 2) :
      l*x ∈ Ioo 0 π := ⟨mul_pos hl.1 ha,(mul_le_mul_of_nonneg_left hb hl.1.le).trans_lt
        (by linarith [hl.2])⟩
  have hd (l : ℝ) (hl : l ∈ Ioo 0 (π/2)) :
      HasDerivAt (fun s => cotlog (s*u)-cotlog (s*v))
        (v/sin (l*v)-u/sin (l*u)) l := by
    have h₁ := (cot_deriv (hx hl hu (huv.trans hv))).comp l ((hasDerivAt_id' l).mul_const u)
    have h₂ := (cot_deriv (hx hl (hu.trans_le huv) hv)).comp l ((hasDerivAt_id' l).mul_const v)
    convert h₁.sub h₂ using 1 <;> first | rfl | ring
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo _ _)
    (fun l hl => (hd l hl).continuousAt.continuousWithinAt)
    (fun l hl => (hd l (interior_subset hl)).hasDerivWithinAt)
  intro l hl
  have hl' := interior_subset hl
  have hi := ratio_sin (mul_pos hl'.1 hu) (mul_le_mul_of_nonneg_left huv hl'.1.le)
    (hx hl' (hu.trans_le huv) hv).2
  rw [mul_div_assoc,mul_div_assoc] at hi
  exact sub_nonneg.mpr (le_of_mul_le_mul_left hi hl'.1)

lemma MK_inc {l r x y : ℝ} (hl : Small l) (hr : Small r) (he : l ≤ r)
    (hx : x ∈ Ioc 0 1) (hy : y ∈ Ioc 0 1) (hn : x ≠ y) :
    MK l x y ≤ MK r x y := by
  have hu := abs_pos.mpr (sub_ne_zero.mpr hn)
  have hv : x+y ≤ 2 := by linarith [hx.2,hy.2]
  have huv : |x-y| ≤ x+y := abs_le.mpr ⟨by linarith [hx.1],by linarith [hy.1]⟩
  have h := cot_pair hu hv huv
    (show l ∈ Ioo 0 (π/2) from ⟨hl.1,by linarith [hl.2]⟩)
    (show r ∈ Ioo 0 (π/2) from ⟨hr.1,by linarith [hr.2]⟩) he
  rw [MK_form,MK_form]
  rcases le_total 0 (x-y) with he'|he'
  · rwa [abs_of_nonneg he'] at h
  · simpa only [abs_of_nonpos he',mul_neg,cot_even] using h

lemma MK_pos {l x y : ℝ} (hl : Small l) (hx : x ∈ Ioc 0 1) (hy : y ∈ Ioc 0 1) (hne : x ≠ y) :
    0 < MK l x y := by
  have hx' := scale_in hl hx
  have hy' := scale_in hl hy
  have hd : l*x < π-l*y := by
    linarith [mul_le_of_le_one_right hl.1.le hx.2,mul_le_of_le_one_right hl.1.le hy.2,hl.2]
  exact add_pos (Dpos hx' hy' (mul_right_injective₀ hl.1.ne' |>.ne hne))
    (Dpos hx' ⟨sub_pos.mpr hy'.2,sub_lt_self _ hy'.1⟩ hd.ne)

end
end SN

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace


abbrev unitM := seg 0 1
variable {l j t L : ℝ} {u z : ℝ → ℝ}

lemma seg_scale {a b s : ℝ} (v : ℝ → ℝ) (hs : 0 < s) (hab : a ≤ b) :
    (∫ y, v y ∂seg (s*a) (s*b)) = s*(∫ x, v (s*x) ∂seg a b) := by
  rw [segI (mul_le_mul_of_nonneg_left hab hs.le),segI hab,
    intervalIntegral.integral_comp_mul_left v hs.ne',smul_eq_mul,mul_inv_cancel_left₀ hs.ne']

lemma one_scale (v : ℝ → ℝ) (hl : 0 < l) :
    (∫ y, v y ∂seg 0 l) = l*(∫ x, v (l*x) ∂unitM) := by
  simpa only [mul_zero,mul_one] using seg_scale v hl zero_le_one

lemma ae_scale {P : ℝ → Prop} (hl : 0 < l) (hp : ∀ᵐ x ∂seg 0 l, P x) :
    ∀ᵐ x ∂unitM, P (l*x) := by
  have hi := ae_times hl.ne' ((ae_restrict_iff' measurableSet_Ioc).mp hp)
  filter_upwards [in_seg,ae_restrict_of_ae hi] with x hx he
  exact he ⟨mul_pos hl hx.1, mul_le_of_le_one_right hl.le hx.2.le⟩

lemma lp_scale (hl : 0 < l) (hu : MemLp u 2 (seg 0 l)) :
    MemLp (fun x => u (l*x)) 2 unitM :=
  scale_Lp hl zero_le_one (by rw [mul_zero,mul_one];exact hu)

lemma Small.lt (hl : Small l) : l < π := by linarith [hl.1,hl.2]
lemma Small.asSeg (hl : Small l) (hu : MemLp u 2 circ) :
    MemLp u 2 (seg 0 l) := (toHemi hu).mono_measure (sub_hemi le_rfl hl.lt.le)

lemma Ksmall (hl : Small l) (x : ℝ) :
    MemLp (fun y => K (x-l*y)) 2 unitM :=
  lp_scale hl.1 (hl.asSeg (minusLp Kper KL x))

lemma Ksmall_sq (hl : Small l) (x : ℝ) :
    (∫ y, K (x-l*y)^2 ∂unitM) ≤ (∫ y, K y^2 ∂circ)/l := by
  rw [le_div_iff₀' hl.1,← one_scale (fun y => K (x-y)^2) hl.1]
  apply le_trans _ (Ksq_bound x)
  exact setIntegral_mono_set (toHemi (minusLp Kper KL x)).integrable_sq
    (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall fun _ h => Ioc_subset_Ioc le_rfl hl.lt.le h)

lemma hsKsmall (hl : Small l) {f : ℝ → ℝ} (hf : Measurable f) :
    HS (fun x y => K (f x-l*y)) unitM unitM :=
  hs_of_bound (Kmeas.comp ((hf.comp measurable_fst).sub (measurable_const.mul measurable_snd)))
    (fun _ => Ksmall hl _) (fun _ => Ksmall_sq hl _)

lemma MK_expand (l x y : ℝ) :
    MK l x y =
      (K (l*x-l*y) - K (-(l*x)-l*y)) + (K ((π-l*x)-l*y) - K ((l*x+π)-l*y)) := by
  unfold MK D
  rw [show -(l*x)-l*y = -(l*x+l*y) by ring,Kneg,
    show π-l*x-l*y = -(l*x-(π-l*y)) by ring,Kneg,
    show l*x+π-l*y=l*x+(π-l*y) by ring]

lemma MKhs (hl : Small l) : HS (MK l) unitM unitM := by
  rw [show MK l = _ from funext fun x => funext (MK_expand l x)]
  exact hs_add (hs_sub (hsKsmall hl (by fun_prop)) (hsKsmall hl (by fun_prop)))
    (hs_sub (hsKsmall hl (by fun_prop)) (hsKsmall hl (by fun_prop)))

lemma MKlp (hl : Small l) (x : ℝ) : MemLp (MK l x) 2 unitM := by
  rw [funext (MK_expand l x)]
  exact ((Ksmall hl (l*x)).sub (Ksmall hl (-(l*x)))).add
    ((Ksmall hl (π-l*x)).sub (Ksmall hl (l*x+π)))


lemma Dsec {x : ℝ} (l : ℝ) (hl : Small l) :
    MemLp (fun y => D x (π-y)) 2 (seg 0 l) := by
  apply sub_Lp π hl.1.le
  rw [sub_zero]
  exact Drow (sub_nonneg.mpr hl.lt.le) le_rfl _

lemma Wedge.small (h : Wedge l j L t u z) : Small l :=
  ⟨h.left,by linarith [h.ord,h.equal]⟩

lemma Wedge.fold (h : Wedge l j L t u z) (x : ℝ) :
    act (seg 0 l) D z (l*x)+act (seg j π) D z (l*x) =
      l*act unitM (MK l) (fun y => z (l*y)) x := by
  have he : act (seg j π) D z (l*x) =
      ∫ y, D (l*x) (π-y)*z y ∂seg 0 l := by
    unfold act
    rw [segRev _ h.right.le π,sub_self, show π-j=l by linarith [h.equal]]
    exact integral_congr_ae (h.symZ.mono fun y hy => congrArg (D (l*x) (π-y) * ·) hy)
  rw [he,act,← integral_add (Dval le_rfl h.lπ.le h.lp _)
    (intPair (Dsec l h.small) (h.lp.mono_measure (sub_hemi le_rfl h.lπ.le))),one_scale _ h.left]
  simp only [act,MK,add_mul]

def zsc (l t : ℝ) (z : ℝ → ℝ) (x : ℝ) := (l/t)*z (l*x)
def usc (l t : ℝ) (u : ℝ → ℝ) (x : ℝ) := u (l*x)/t

lemma Wedge.scaled (h : Wedge l j L t u z) :
    ∀ᵐ x ∂unitM, (L/l)*zsc l t z x =
      act unitM (MK l) (zsc l t z) x + MK l x 1 := by
  have hh := ae_scale h.left (ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Ioc le_rfl h.lπ.le) h.der)
  filter_upwards [hh] with x hx
  rw [h.fold x,Dsym l,Dsym j, show j=π-l by linarith [h.equal]] at hx
  have he : act unitM (MK l) (zsc l t z) x =
      (l/t)*act unitM (MK l) (fun y => z (l*y)) x := by
    unfold act zsc
    simp_rw [mul_left_comm (MK l x _) (l/t),integral_const_mul]
  rw [he,show MK l x 1 = D (l*x) l + D (l*x) (π-l) by rw [MK,mul_one],zsc]
  have ht := h.tp
  have hl := h.left
  field_simp
  linarith only [hx]

lemma Wedge.zLp (h : Wedge l j L t u z) : MemLp (zsc l t z) 2 unitM :=
  (lp_scale h.left (h.lp.mono_measure (sub_hemi le_rfl h.lπ.le))).const_mul _

lemma Wedge.zNN (h : Wedge l j L t u z) : 0 ≤ᵐ[unitM] zsc l t z := by
  have hh := ae_scale h.left (ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Ioc le_rfl h.lπ.le) h.nn)
  exact hh.mono fun _ hx => mul_nonneg (div_pos h.left h.tp).le hx

lemma Wedge.recover (h : Wedge l j L t u z) (x : ℝ) (hx : x ∈ Icc 0 1) :
    usc l t u x = 1+∫ y, zsc l t z y ∂seg x 1 := by
  have hv := h.slope (l*x) l (mul_nonneg h.left.le hx.1)
    (mul_le_of_le_one_right h.left.le hx.2) h.lπ.le
  have hd := seg_scale z h.left hx.2
  rw [mul_one,hv,h.top] at hd
  unfold usc zsc
  rw [integral_const_mul]
  have ht := h.tp
  field_simp
  linarith only [hd]

end
end SN

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace


variable {l j t L b k s R : ℝ} {u z v w : ℝ → ℝ}

lemma MK_at (hl : Small l) : ∀ᵐ x ∂unitM, 0 < MK l x 1 := by
  filter_upwards [in_seg] with x hx
  exact MK_pos hl (Ioo_subset_Ioc_self hx) ⟨zero_lt_one,le_rfl⟩ hx.2.ne

lemma MK_ae (hl : Small l) : ∀ᵐ x ∂unitM, ∀ᵐ y ∂unitM, 0 ≤ MK l x y := by
  filter_upwards [in_seg] with x hx
  filter_upwards [in_seg,off_atom x] with y hy he
  exact (MK_pos hl (Ioo_subset_Ioc_self hx) (Ioo_subset_Ioc_self hy) he.symm).le

lemma Wedge.scaled_strict (h : Wedge l j L t u z) :
    ∀ᵐ x ∂unitM, act unitM (MK l) (zsc l t z) x < (L/l)*zsc l t z x := by
  filter_upwards [h.scaled,MK_at h.small] with x hx hy
  rw [hx];exact lt_add_of_pos_right _ hy

lemma scaled_order (h : Wedge l j L t u z) (h' : Wedge b k R s v w)
    (hl : l ≤ b) (hr : R/b ≤ L/l) : zsc l t z ≤ᵐ[unitM] zsc b s w := by
  apply schur_order (MKhs h'.small) (MK_sym b) h'.zLp h'.zNN h'.scaled_strict
    h.zLp h'.zLp _ (MK_ae h'.small)
  filter_upwards [in_seg,h.scaled,h'.scaled,h.zNN,MK_ae h'.small] with x hx he he' h0 ha
  have h₁ := MK_inc h.small h'.small hl (Ioo_subset_Ioc_self hx)
    (show (1:ℝ) ∈ Ioc 0 1 from ⟨zero_lt_one,le_rfl⟩) hx.2.ne
  have h₂ : act unitM (MK l) (zsc l t z) x - act unitM (MK b) (zsc b s w) x ≤
      act unitM (MK b) (excess (zsc l t z) (zsc b s w)) x := by
    unfold act
    have hᵢ := intPair (MKlp h.small x) h.zLp
    have hⱼ := intPair (MKlp h'.small x) h'.zLp
    rw [← integral_sub hᵢ hⱼ]
    apply integral_mono_ae (hᵢ.sub hⱼ) (intPair (MKlp h'.small x) (exLp h.zLp h'.zLp))
    filter_upwards [in_seg,h.zNN,off_atom x,ha] with y hy hzy hne hpy
    have hi := MK_inc h.small h'.small hl (Ioo_subset_Ioc_self hx)
      (Ioo_subset_Ioc_self hy) hne.symm
    simp only [Pi.sub_apply]
    calc
      _ ≤ MK b x y*zsc l t z y - MK b x y*zsc b s w y :=
        sub_le_sub (mul_le_mul_of_nonneg_right hi hzy) le_rfl
      _ ≤ _ := by rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) hpy
  have hn := mul_le_mul_of_nonneg_right hr h0
  change R/b*zsc l t z x ≤ _ at hn
  rw [mul_sub,he']
  linarith only [h₁,h₂,he,hn]


lemma Wedge.usPos (h : Wedge l j L t u z) {x : ℝ} (hx : x ∈ Icc 0 1) : 0 ≤ usc l t u x := by
  have hx' : l*x ∈ Icc 0 π := ⟨mul_nonneg h.left.le hx.1, (mul_le_of_le_one_right h.left.le hx.2).trans h.lπ.le⟩
  have hl := h.fall.antitoneOn hx' ⟨h.left.le,h.lπ.le⟩ (mul_le_of_le_one_right h.left.le hx.2)
  exact div_nonneg ((h.tp.le.trans_eq h.top.symm).trans hl) h.tp.le

def usNorm (l t : ℝ) (u : ℝ → ℝ) := ∫ x, usc l t u x^2 ∂unitM

lemma Wedge.usInt (h : Wedge l j L t u z) : Integrable (fun x => usc l t u x^2) unitM :=
  contInt (by have hc := h.cont;unfold usc;fun_prop)

lemma us_order (h : Wedge l j L t u z) (h' : Wedge b k R s v w)
    (hl : l ≤ b) (hr : R/b ≤ L/l) : usNorm l t u ≤ usNorm b s v := by
  apply integral_mono_ae h.usInt h'.usInt
  filter_upwards [in_seg] with x hx
  apply pow_le_pow_left₀ (h.usPos (Ioo_subset_Icc_self hx)) _ 2
  rw [h.recover x (Ioo_subset_Icc_self hx),h'.recover x (Ioo_subset_Icc_self hx)]
  have hi : Ioc x 1 ⊆ Ioc 0 (1:ℝ) := Ioc_subset_Ioc hx.1.le le_rfl
  exact add_le_add le_rfl (integral_mono_ae ((int_two h.zLp).mono_measure
    (Measure.restrict_mono hi le_rfl)) ((int_two h'.zLp).mono_measure
    (Measure.restrict_mono hi le_rfl)) (ae_restrict_of_ae_restrict_of_subset hi
      (scaled_order h h' hl hr)))

lemma Wedge.usIdent (h : Wedge l j L t u z) {d : ℝ} (ht : t^2 = d/L)
    (hn : 2*((∫ x, u x^2 ∂seg 0 l)+(∫ x, u x^2 ∂seg j π)) = 1) :
    L/l = 4*d * usNorm l t u := by
  have he : (∫ x, u x^2 ∂seg j π) = ∫ x, u x^2 ∂seg 0 l := by
    rw [segRev _ h.right.le π,sub_self,show π-j=l by linarith [h.equal]]
    apply integral_congr_ae
    filter_upwards [in_seg] with x hx
    rw [h.symU (Ioo_subset_Icc_self hx),neg_sq]
  rw [he,one_scale _ h.left] at hn
  have hd : d=t^2*L := by rw [ht,div_mul_cancel₀ _ h.pos.ne']
  unfold usNorm usc
  simp_rw [div_pow,integral_div]
  rw [hd]
  have hl := h.left
  have hp := h.tp
  field_simp
  nlinarith only [hn,congrArg (· * L) hn]


structure Witness (d c m : ℝ) : Prop where
  point : ∃ l j t L u z, Wedge l j L t u z ∧ m=4*l ∧ L=c+4*d*l ∧
    L/l = 4*d * usNorm l t u

lemma Witness.not_lt {d c m n : ℝ} (hd : 0 < d) (hc : 0 < c)
    (h : Witness d c m) (h' : Witness d c n) : ¬m<n := by
  obtain ⟨l,j,t,L,u,z,hu,hm,hL,he⟩ := h.point
  obtain ⟨b,k,s,R,v,w,hv,hn,hR,he'⟩ := h'.point
  intro hlt
  have hl : l < b := by linarith
  have hr : R/b < L/l := by
    rw [div_lt_div_iff₀ hv.left hu.left,hL,hR]
    nlinarith only [mul_lt_mul_of_pos_left hl hc]
  exact hr.not_ge (by
    rw [he,he']
    exact mul_le_mul_of_nonneg_left (us_order hu hv hl.le hr.le) (by positivity))

lemma Witness.unique {d c m n : ℝ} (hd : 0 < d) (hc : 0 < c)
    (h : Witness d c m) (h' : Witness d c n) : m=n :=
  le_antisymm (le_of_not_gt (h'.not_lt hd hc h)) (le_of_not_gt (h.not_lt hd hc h'))

lemma Ends.four {p a : ℝ} (h : Ends w v u p a t l j) (ht : 0 < t) :
    mass w = 4*l ∧ j = π-l := by
  obtain ⟨z,hz⟩ := h.wedge ht
  rw [h.mass_eq]; constructor <;> linarith [hz.equal]

lemma Win.witness {d c : ℝ} (h : Win d c w v) (hd : 0 < d) (hc : 0 < c) :
    Witness d c (mass w) := by
  have hw := h.ae (wrap_eq _).symm (wrap_eq _).symm
  have hq := hw.qpos hc hd.le
  obtain ⟨p,r,ha⟩ := exists_axis hw (per_wrap _) hq
  obtain ⟨u,a,hp⟩ := peak_of_win hw (per_wrap _) (per_wrap _) hd.le hq ha
  obtain ⟨i,k,hk⟩ := hp.ends
  have ht := sqrt_pos.mpr (div_pos hd hq)
  obtain ⟨z,hz⟩ := hk.wedge ht
  have hm := (hk.four ht).1
  exact ⟨i,k,_,_,_,_,hz,(integral_congr_ae (wrap_eq w)).symm.trans hm,
    by rw [hw.eq,hm]; ring,hz.usIdent (sq_sqrt (div_pos hd hq).le) hk.norm_eq⟩

end
end SN

/-! ## Positivity for every finite price -/

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace


lemma near_zero (M : ℝ) : ∃ r : ℝ, 0 < r ∧ r < π ∧
    ∀ x, x ≠ 0 → |x| < r → M ≤ cotlog x := by
  have hc : Continuous (fun x => cos (x/2) - exp M*sin (x/2)) := by fun_prop
  have hi := (hc.tendsto 0).eventually (lt_mem_nhds (a := 0) (by simp))
  obtain ⟨ε,hε,hδ⟩ := Metric.mem_nhds_iff.mp
    (hi.and (gt_mem_nhds pi_pos))
  refine ⟨min ε (π/2),lt_min hε (by positivity),(min_le_right _ _).trans_lt (by linarith [pi_pos]),?_⟩
  intro x hn hx
  have he : cotlog |x| = cotlog x := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,cot_even]
  rw [← he]
  have ht := hδ (show |x| ∈ Metric.ball (0:ℝ) ε from by
    simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_abs] using hx.trans_le (min_le_left _ _))
  have hh : |x| ∈ Ioo 0 π := ⟨abs_pos.mpr hn, ht.2⟩
  have hs := sin_pos_of_pos_of_lt_pi (x := |x|/2) (by linarith [hh.1]) (by linarith [hh.2,pi_pos])
  have hv : exp M * sin (|x|/2) < cos (|x|/2) := sub_pos.mp ht.1
  rw [cot_form hh,le_sub_iff_add_le,← exp_le_exp,exp_add,exp_log hs,
    exp_log ((mul_pos (exp_pos M) hs).trans hv)]
  exact hv.le

def bump (r : ℝ) (x : ℝ) :=
  (Ioc 0 r).indicator (fun _ => (1:ℝ)) x -
    (Ioc π (π+r)).indicator (fun _ => (1:ℝ)) x
def double (r : ℝ) := (Ioc 0 r ∪ Ioc π (π+r)).indicator (fun _ => (1:ℝ))

lemma bumpBd (r : ℝ) : Bd (bump r) := (Bd.ind measurableSet_Ioc).sub (Bd.ind measurableSet_Ioc)
lemma doubleBox (r : ℝ) : Box (double r) :=
  box_ind (measurableSet_Ioc.union measurableSet_Ioc)

variable {r : ℝ}

lemma bumpSq (h : r < π) (x : ℝ) : bump r x ^ 2 = double r x := by
  by_cases hx : x ∈ Ioc 0 r
  · have he : x ∉ Ioc π (π+r) := fun hh => (hx.2.trans_lt h).not_ge hh.1.le
    simp [bump,double,hx,he]
  by_cases hy : x ∈ Ioc π (π+r) <;> simp [bump,double,hx,hy]

lemma smallInt {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 2*π) (f : ℝ → ℝ) :
    (∫ x, f x*(Ioc a b).indicator (fun _ => 1) x ∂circ) = ∫ x, f x ∂seg a b := by
  rw [int_ind f measurableSet_Ioc,circ,seg,Measure.restrict_restrict_of_subset (Ioc_subset_Ioc ha hb)]

lemma bump_pair (hr : 0 < r) (h : r < π) {f : ℝ → ℝ} (hf : MemLp f 2 circ) :
    (∫ x, f x * bump r x ∂circ) = (∫ x, f x ∂seg 0 r) - ∫ x, f (π+x) ∂seg 0 r := by
  simp only [bump,mul_sub]
  rw [integral_sub ((Bd.ind measurableSet_Ioc).pair hf) ((Bd.ind measurableSet_Ioc).pair hf),
    smallInt le_rfl (show r ≤ 2*π by linarith [pi_pos]),
    smallInt pi_pos.le (show π+r ≤ 2*π by linarith),
    segI hr.le (fun x => f (π+x)),intervalIntegral.integral_comp_add_left f,add_zero,
    segI (show π ≤ π+r by linarith)]


lemma bump0 (hr : 0 < r) (h : r < π) : (∫ x, bump r x ∂circ) = 0 := by
  simpa using bump_pair hr h (memLp_const (1:ℝ))

lemma doubleM (hr : 0 < r) (h : r < π) : mass (double r) = 2*r := by
  have he (x) : double r x = bump r x*bump r x := by rw [← bumpSq h,sq]
  unfold mass
  simp_rw [he]
  rw [bump_pair hr h (bumpBd r).lp]
  have h₁ : (∫ x, bump r x ∂seg 0 r) = (r-0)*1 := by
    rw [← segOne hr.le]
    apply integral_congr_ae
    filter_upwards [in_seg] with x hx
    have hx' : x ∉ Ioc π (π+r) := fun hh => (hx.2.trans h).not_ge hh.1.le
    simp [bump, hx',Ioo_subset_Ioc_self hx]
  have h₂ : (∫ x, bump r (π+x) ∂seg 0 r) = (r-0)*(-1) := by
    rw [← segOne hr.le]
    apply integral_congr_ae
    filter_upwards [in_seg] with x hx
    have hx' : π+x ∉ Ioc 0 r := fun hh => by linarith [hh.2,hx.1]
    have hy : π+x ∈ Ioc π (π+r) := ⟨by linarith [hx.1],by linarith [hx.2]⟩
    simp [bump, hx',hy]
  rw [h₁,h₂];ring

lemma Vraw {f : ℝ → ℝ} (hf : MemLp f 2 circ) (x : ℝ) :
    V f x = ∫ y, K (x-y)*f y ∂circ := by
  rw [← V_ae (wrap_eq f),V_kernel (per_wrap _) (wrap_Lp hf)]
  exact integral_congr_ae ((wrap_eq f).mono fun y hy => congrArg (K (x-y)* ·) hy)

lemma bumpV (hr : 0 < r) (h : r < π) (x : ℝ) :
    V (bump r) x - V (bump r) (π+x) = 2*(∫ y, cotlog (x-y) ∂seg 0 r) := by
  rw [Vraw (bumpBd r).lp,Vraw (bumpBd r).lp,bump_pair hr h (minusLp Kper KL _),
    bump_pair hr h (minusLp Kper KL _)]
  have h₁ (y : ℝ) : K (x-(π+y)) = K (π-(x-y)) := by rw [show x-(π+y) = -(π-(x-y)) by ring,Kneg]
  have h₂ (y : ℝ) : K (π+x-y) = K (π-(x-y)) := by
    rw [show π+x-y = -(π-(x-y))+2*π by ring,Kper,Kneg]
  have hi : seg 0 r ≤ circ := Measure.restrict_mono
    (Ioc_subset_Ioc le_rfl (by linarith [pi_pos])) le_rfl
  have he : Integrable (fun y => K (π-(x-y))) (seg 0 r) := by
    simp_rw [← h₂];exact (int_two (minusLp Kper KL _)).mono_measure hi
  simp only [h₁,h₂,add_sub_add_left_eq_sub,cotlog]
  rw [integral_sub ((int_two (minusLp Kper KL _)).mono_measure hi) he]
  ring

lemma best_pos {d c : ℝ} (h : Best d c) : 0 < c := by
  obtain ⟨r,hr,hπ,hb⟩ := near_zero (2*d+1)
  have hf := (bumpBd r).lp
  have hl : Q (bump r) ≤ (c+d*(2*r))*(2*r) := by
    have he (x : ℝ) : bump r x = 0 ∨ double r x = 1 := by
      by_cases hx : x ∈ Ioc 0 r ∪ Ioc π (π+r)
      · right;exact indicator_of_mem hx _
      · left; simp only [mem_union,not_or] at hx; simp [bump,hx.1,hx.2]
    have ht := h.supp (doubleBox r) hf (bump0 hr hπ) (Eventually.of_forall he)
    simpa only [bumpSq hπ,mass,show (∫ x, double r x ∂circ) = 2*r from doubleM hr hπ] using ht
  have hu : (2*(r*(2*d+1)))*r ≤ Q (bump r) := by
    rw [← Vself hf,bump_pair hr hπ (VM hf)]
    have hi : seg 0 r ≤ circ := Measure.restrict_mono
      (Ioc_subset_Ioc le_rfl (by linarith [pi_pos])) le_rfl
    have h₁ := (int_two (VM hf)).mono_measure hi
    have h₂ := (int_two (plusLp (Vp _) (VM hf) π)).mono_measure hi
    rw [← integral_sub h₁ h₂]
    have hct : 2*(r*(2*d+1))*r = ∫ _x, 2*(r*(2*d+1)) ∂seg 0 r := by rw [segOne hr.le];ring
    rw [hct]
    apply integral_mono_ae (integrable_const _) (h₁.sub h₂)
    filter_upwards [in_seg] with x hx
    simp only [Pi.sub_apply,bumpV hr hπ]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
    have hz : r*(2*d+1) = ∫ _y, 2*d+1 ∂seg 0 r := by rw [segOne hr.le];ring
    rw [hz]
    have he : Integrable (fun y => cotlog (x-y)) (seg 0 r) := by
      have hp := (plusLp Kper KL (π-x)).mono_measure hi
      simp only [cotlog,show ∀ y, π-(x-y) = π-x+y by intro y;ring]
      exact ((int_two (minusLp Kper KL x)).mono_measure hi).sub (int_two hp)
    apply integral_mono_ae (integrable_const _) he
    filter_upwards [in_seg, off_atom x] with y hy hn
    exact hb _ (sub_ne_zero.mpr hn.symm) (abs_lt.mpr
      ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩)
  have ht : r ≤ c := by
    rw [← mul_assoc] at hl
    have he := le_of_mul_le_mul_right (hu.trans hl) (show 0 < r by exact hr)
    linarith
  exact hr.trans_le ht

end
end SN

/-! ## Attainment at any prescribed fraction of the circle -/

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace


variable {w f w' f' : ℝ → ℝ} {d c c' α : ℝ}

lemma Win.mass_full (h : Win 0 c w f) : mass w = 2*π := by
  have hw := h.ae (wrap_eq _).symm (wrap_eq _).symm
  have hq := hw.qpos (best_pos h.best) le_rfl
  obtain ⟨p,r,ha⟩ := exists_axis hw (per_wrap _) hq
  obtain ⟨u,a,hp⟩ := peak_of_win hw (per_wrap _) (per_wrap _) le_rfl hq ha
  obtain ⟨l,j,he⟩ := hp.ends
  rw [zero_div,sqrt_zero] at he
  have hh : l=j := by
    rcases he.ord.eq_or_lt with h0|h0
    · exact h0
    have h₁ : u (p+j) < u (p+l) := he.fall ⟨he.left.le,he.ord.trans he.right.le⟩
      ⟨he.left.le.trans he.ord,he.right.le⟩ h0
    linarith [he.top,he.bot]
  apply (integral_congr_ae (wrap_eq w)).symm.trans
  rw [← show mass (wrap w) = (∫ x, wrap w x ∂circ) from rfl,he.mass_eq,hh]
  ring

lemma Win.same (h : Win d c w f) (h' : Win d c' w' f') : c = c' := by
  linarith only [h.best _ _ h'.feas,h'.best _ _ h.feas,h.eq,h'.eq]

lemma Win.unique (hd : 0 ≤ d) (h : Win d c w f) (h' : Win d c' w' f') :
    mass w = mass w' := by
  subst_vars
  rcases hd.eq_or_lt with he|hp
  · subst d;rw [h.mass_full,h'.mass_full]
  have he := h.same h'
  subst c'
  have hc := best_pos h.best
  exact Witness.unique hp hc (h.witness hp hc) (h'.witness hp hc)

/-- A supporting affine bound, attained at the prescribed mass. -/
structure Tangent (α c d : ℝ) : Prop where
  cp : 0 < c
  dp : 0 < d
  best : Best d c
  attained : ∃ w f, Win d c w f ∧ mass w = 2*π*α

theorem tangent_exists (hα : 0 < α) (hα' : α < 1) : ∃ c d, Tangent α c d := by
  choose e W F h using fun x : ℝ => exists_win (le_max_right x 0)
  let M := fun x => mass (W x)
  have hc : Continuous M := by
    apply continuous_iff_continuousAt.mpr
    intro x;apply (tendsto_iff_ultrafilter _ _ _).mpr
    intro U hU
    have ht : Tendsto (fun y : ℝ => max y 0) U (𝓝 (max x 0)) :=
      ((continuous_id.max continuous_const).tendsto x).mono_left hU
    obtain ⟨c,v,g,hv,hh⟩ := win_limit U h ht
    rw [Win.unique (le_max_right _ _) hv (h x)] at hh
    exact hh
  have hm : M 0 = 2*π := by
    have hh := h 0
    rw [max_self] at hh
    exact hh.mass_full
  let D := 1/α
  have hp : 0 < D := by unfold D;positivity
  have hD : M D < 2*π*α := by
    have hh := h D
    rw [max_eq_left hp.le] at hh
    apply lt_of_mul_lt_mul_left _ hp.le
    change D * mass (W D) < _
    rw [show D*(2*π*α)=2*π by unfold D;field_simp]
    linarith [hh.feas.le,hh.eq,best_pos hh.best,pi_pos]
  have hi : 2*π*α < M 0 := by rw [hm];exact mul_lt_of_lt_one_right tau hα'
  obtain ⟨d,hd,he⟩ := intermediate_value_Icc' hp.le hc.continuousOn
    (show 2*π*α ∈ Icc (M D) (M 0) from ⟨hD.le,hi.le⟩)
  have hd' : 0 < d := hd.1.lt_of_ne (by intro h0; rw [← h0] at he; linarith)
  have hh := h d
  rw [max_eq_left hd'.le] at hh
  exact ⟨e d,d,best_pos hh.best,hd',hh.best,_,_,hh,he⟩

lemma Tangent.size (h : Tangent α c d) (h' : Win d c w f) : mass w = 2*π*α := by
  obtain ⟨_,_,hv,hm⟩ := h.attained
  exact (Win.unique h.dp.le h' hv).trans hm

end
end SN

/-! ## The local bound on a half circle -/

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace


def mirrorBody (f : ℝ → ℝ) (x : ℝ) := if x ≤ π then f x else f (2*π-x)
def mirror (f : ℝ → ℝ) := wrap (mirrorBody f)
lemma mirrorP (f : ℝ → ℝ) : Per (mirror f) := per_wrap _

lemma mirror_pos (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Ioo 0 π) : mirror f x = f x := by
  have hm : x ∈ Ioc 0 (0+2*π) := ⟨hx.1,by linarith [pi_pos,hx.2]⟩
  rw [mirror, wrap,Function.comp_apply,(toIocMod_eq_self _).mpr hm,mirrorBody,if_pos hx.2.le]

lemma mirror_neg (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Ioo 0 π) : mirror f (-x) = f x := by
  have hm : -x+2*π ∈ Ioc 0 (0+2*π) := ⟨by linarith [pi_pos,hx.2],by linarith [hx.1]⟩
  rw [← mirrorP f (-x),mirror,wrap,Function.comp_apply,(toIocMod_eq_self _).mpr hm,
    mirrorBody,if_neg (by linarith [hx.2]),show 2*π-(-x+2*π)=x by ring]

variable {f w : ℝ → ℝ}

lemma circle_split : circ = seg 0 π + seg π (2*π) := by
    unfold circ seg
    rw [← Measure.restrict_union (Ioc_disjoint_Ioc_of_le (a := (0:ℝ)) (b := π) (d := 2*π) le_rfl) measurableSet_Ioc,
      Ioc_union_Ioc_eq_Ioc pi_pos.le (by linarith [pi_pos])]

lemma lp_glue {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : MemLp f 2 μ) (k : MemLp f 2 ν) : MemLp f 2 (μ+ν) :=
  (memLp_two_iff_integrable_sq ((int_two h).add_measure (int_two k)).aestronglyMeasurable).mpr
    (h.integrable_sq.add_measure k.integrable_sq)

lemma mirrorLp (hf : MemLp f 2 hemi) : MemLp (mirror f) 2 circ := by
  apply wrap_Lp
  have he := circle_split
  rw [he]
  apply lp_glue
  · apply hf.ae_eq
    filter_upwards [in_seg] with x hx
    simp [mirrorBody,hx.2.le]
  · have hi : MemLp (fun x => f (2*π-x)) 2 (seg π (2*π)) := by
      apply sub_Lp _ (by linarith [pi_pos])
      rw [sub_self,show 2*π-π=π by ring];exact hf
    apply hi.ae_eq
    filter_upwards [in_seg] with x hx
    simp [mirrorBody,hx.1.not_ge]

lemma mirror_ae {P : ℝ → ℝ → Prop} (h : ∀ᵐ x ∂hemi, P (f x) (w x)) :
    ∀ᵐ x ∂circ, P (mirror f x) (mirror w x) := by
  have he := circle_split
  rw [he,ae_add_measure_iff]
  constructor
  · filter_upwards [in_seg,h] with x hx hh
    rwa [mirror_pos _ hx,mirror_pos _ hx]
  · have h' := aeRev (2*π) h
    rw [show 2*π-π=π by ring,sub_zero] at h'
    filter_upwards [in_seg,h'] with x hx hh
    have hi : 2*π-x ∈ Ioo 0 π := ⟨by linarith [hx.2],by linarith [hx.1]⟩
    rw [show x = -(2*π-x)+2*π by ring, mirrorP _,mirrorP _,mirror_neg _ hi,mirror_neg _ hi]
    exact hh


lemma mirror_int (hf : MemLp f 2 hemi) :
    (∫ x, mirror f x ∂circ) = 2*(∫ x, f x ∂hemi) := by
  rw [split_circ (mirrorP _) (int_two (mirrorLp hf)) 0,two_mul]
  simp only [zero_add,zero_sub]
  exact congrArg₂ (· + ·)
    (integral_congr_ae (in_seg.mono fun _ hx => mirror_pos _ hx))
    (integral_congr_ae (in_seg.mono fun _ hx => mirror_neg _ hx))

lemma mirror_square (hf : MemLp f 2 hemi) :
    (∫ x, mirror f x^2 ∂circ) = 2*(∫ x, f x^2 ∂hemi) := by
  rw [split_circ (per_sq (mirrorP _)) (mirrorLp hf).integrable_sq 0,two_mul]
  simp only [zero_add,zero_sub]
  exact congrArg₂ (· + ·)
    (integral_congr_ae (in_seg.mono fun _ hx => congrArg (· ^2) (mirror_pos _ hx)))
    (integral_congr_ae (in_seg.mono fun _ hx => congrArg (· ^2) (mirror_neg _ hx)))

lemma mirror_A (hf : MemLp f 2 hemi) (n : ℕ) : A (mirror f) n = 2*H f n := by
  rw [A,(pair_hemi (mirrorP _) (mirrorLp hf) (coP n) (coM n) 0).2,H,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [in_seg] with x hx
  rw [zero_add,zero_sub,co_neg,mirror_pos _ hx,mirror_neg _ hx];ring

lemma mirror_B (hf : MemLp f 2 hemi) (n : ℕ) : B (mirror f) n = 0 := by
  rw [B,(pair_hemi (mirrorP _) (mirrorLp hf) (siP n) (siM n) 0).2]
  apply integral_eq_zero_of_ae
  filter_upwards [in_seg] with x hx
  simp [si_neg,mirror_pos _ hx,mirror_neg _ hx]

lemma sum_H (hf : MemLp f 2 hemi) : Summable (fun n => H f n ^ 2) := by
  apply Summable.of_nonneg_of_le (fun n => sq_nonneg _) _ (sum_A (mirrorLp hf))
  intro n;rw [mirror_A hf];nlinarith [sq_nonneg (H f n)]

def hqt (f : ℝ → ℝ) (n : ℕ) := H f n^2 / fr n
def hQ (f : ℝ → ℝ) := 2*∑' n, hqt f n

lemma sum_hqt (hf : MemLp f 2 hemi) : Summable (hqt f) :=
  .of_nonneg_of_le (fun n => div_nonneg (sq_nonneg _) (fr_pos n).le)
    (fun n => div_le_self (sq_nonneg _) (fr_one _)) (sum_H hf)

lemma mirror_Q (hf : MemLp f 2 hemi) : Q (mirror f) = 2*hQ f := by
  rw [Q,hQ,← mul_assoc,← tsum_mul_left]
  apply tsum_congr;intro n
  rw [qt,pw,mirror_A hf,mirror_B hf,hqt];ring

structure LocalData (w f : ℝ → ℝ) : Prop where
  lp : MemLp f 2 hemi
  wt : MemLp w 2 hemi
  box : ∀ᵐ x ∂hemi, w x ∈ Icc 0 1
  mean : (∫ x, f x ∂hemi) = 0
  supp : ∀ᵐ x ∂hemi, f x = 0 ∨ w x = 1

lemma LocalData.fullbox (h : LocalData w f) : Box (mirror w) := by
  have hi := mirror_ae (f := w) (w := w) (P := fun u v => u ∈ Icc 0 1) h.box
  exact ⟨(mirrorLp h.wt).aestronglyMeasurable,hi.mono fun _ hx => hx.1,hi.mono fun _ hx => hx.2⟩

lemma LocalData.fullmean (h : LocalData w f) : (∫ x, mirror f x ∂circ) = 0 := by
  rw [mirror_int h.lp,h.mean,mul_zero]

lemma LocalData.fullsupp (h : LocalData w f) :
    ∀ᵐ x ∂circ, mirror f x = 0 ∨ mirror w x = 1 :=
  mirror_ae (P := fun u v => u = 0 ∨ v = 1) h.supp

lemma local_bound {c d : ℝ} (hb : Best d c) (h : LocalData w f) :
    hQ f ≤ (c + 2*d*(∫ x, w x ∂hemi)) * (∫ x, f x^2 ∂hemi) := by
  have he := hb.supp h.fullbox (mirrorLp h.lp) h.fullmean h.fullsupp
  rw [mirror_Q h.lp,mirror_square h.lp,mass,mirror_int h.wt] at he
  linarith only [he]

end
end SN

/-! ## Equality for the local bound -/

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace


variable {α d c l j a p t : ℝ} {u f w : ℝ → ℝ}

def cap (α x : ℝ) := if x ≤ π*α/2 ∨ π-x ≤ π*α/2 then (1:ℝ) else 0
lemma cap_flip (α x) : cap α (π-x) = cap α x := by simp only [cap,sub_sub_cancel,or_comm]

lemma Ends.caps (h : Ends w f u p a t l j) (ht : 0 < t)
    (hm : mass w = 2*π*α) :
    ∀ᵐ x ∂hemi, w (p+x) = cap α x ∧ w (p-x) = cap α x := by
  obtain ⟨he,he'⟩ := h.four ht
  have hl : l=π*α/2 := by linarith only [hm,he]
  filter_upwards [h.sides,in_seg,off_atom j] with x hx hi hn
  have hu : x ∈ ends l j ↔ x ≤ π*α/2 ∨ π-x ≤ π*α/2 := by
    simp only [ends,mem_union,mem_Ioc,hi.1,hi.2.le,true_and,and_true]
    rw [hl]
    have hj : j < x ↔ π-x ≤ π*α/2 := by
      constructor
      · intro h';linarith only [h',he',hl]
      intro h';exact lt_of_le_of_ne (by linarith only [h',he',hl]) hn.symm
    rw [hj]
  rw [hx.1,hx.2.1,cap]
  by_cases hs : x ∈ ends l j
  · rw [indicator_of_mem hs,if_pos (hu.mp hs)]; exact ⟨rfl,rfl⟩
  rw [indicator_of_notMem hs,if_neg (mt hu.mpr hs)]; exact ⟨rfl,rfl⟩

lemma norm_win (h : Best d c) (hw : Box w) (hf : MemLp f 2 circ)
    (hm : (∫ x, f x ∂circ) = 0) (hs : ∀ᵐ x ∂circ, f x = 0 ∨ w x = 1)
    (hn : 0 < ∫ x, f x^2 ∂circ)
    (he : Q f = (c+d*mass w)*(∫ x, f x^2 ∂circ)) :
    ∃ k : ℝ, Win d c w (fun x => k*f x) := by
  let k := (√(∫ x, f x^2 ∂circ))⁻¹
  have hk : k^2*(∫ x, f x^2 ∂circ) = 1 := by unfold k; rw [inv_pow,sq_sqrt hn.le,inv_mul_cancel₀ hn.ne']
  have hi := hf.const_mul k
  refine ⟨k,h,makeFeas hw hi (by rw [integral_const_mul,hm,mul_zero])
    hi.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _) ?_ ?_,?_⟩
  · simp_rw [mul_pow,integral_const_mul,hk];exact le_rfl
  · filter_upwards [hs] with x hx
    rcases hx with hx|hx <;> simp [hx]
  · rw [Q_scale,he,mul_left_comm,hk,mul_one]

lemma local_rigid (ht : Tangent α c d) (h : LocalData w f)
    (hn : 0 < ∫ x, f x^2 ∂hemi)
    (he : hQ f = (c+2*d*(∫ x, w x ∂hemi))*(∫ x, f x^2 ∂hemi)) :
    H f 0 ≠ 0 ∧ w =ᵐ[hemi] cap α := by
  obtain ⟨k,hw⟩ := norm_win ht.best h.fullbox (mirrorLp h.lp) h.fullmean h.fullsupp
    (by rw [mirror_square h.lp];exact mul_pos two_pos hn)
    (by rw [mirror_Q h.lp,mirror_square h.lp,mass,mirror_int h.wt,he];ring)
  let g := fun x => k*mirror f x
  have hp : Per g := by intro x;dsimp only [g];rw [mirrorP]
  have hz : B g 0 = 0 := by
    unfold B g;simp_rw [mul_assoc,integral_const_mul]
    change k*B (mirror f) 0 = 0
    rw [mirror_B h.lp,mul_zero]
  have hq := hw.qpos ht.cp ht.dp.le
  obtain ⟨p,r,ha,hp'⟩ := even_axis hw hp hq hz
  obtain ⟨u,a,hfit⟩ := peak_of_win hw hp (mirrorP _) ht.dp.le hq ha
  obtain ⟨l,j,hs⟩ := hfit.ends
  have hc := hs.caps (sqrt_pos.mpr (div_pos ht.dp hq)) (ht.size hw)
  constructor
  · have hA : A g 0 ≠ 0 := (first_nonzero hw hp hq).resolve_right (not_not.mpr hz)
    intro h0;apply hA
    unfold A g;simp_rw [mul_assoc,integral_const_mul]
    change k*A (mirror f) 0 = 0
    rw [mirror_A h.lp,h0];ring
  rcases hp' with rfl|rfl
  · filter_upwards [hc,in_seg] with x hx hxi
    simpa only [zero_add,mirror_pos _ hxi] using hx.1
  have hf' := aeRev π hc
  rw [sub_self,sub_zero] at hf'
  filter_upwards [hf',in_seg] with x hx hxi
  simpa only [sub_sub_cancel,mirror_pos _ hxi,cap_flip] using hx.2

end
end SN

/-! ## An odd cosine profile for the upper bound -/

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace


variable {α d c l j a p t L : ℝ} {u f w : ℝ → ℝ}

lemma Ends.anti (h : Ends w f u p a t l j) (ht : 0 < t) :
    ∀ᵐ x ∂hemi, f (p+(π-x)) = -f (p+x) := by
  obtain ⟨z,hz⟩ := h.wedge ht
  have he := (h.four ht).2
  have hh := aeRev π h.sides
  rw [sub_self,sub_zero] at hh
  filter_upwards [h.sides,hh,in_seg,off_atom l,off_atom j] with x hs hy hx hn hn'
  rw [hy.2.2.1,hs.2.2.1]
  by_cases hi : x < l
  · rw [indicator_of_mem (show π-x ∈ ends l j from
        .inr ⟨by linarith,by linarith [hx.1]⟩),
        indicator_of_mem (show x ∈ ends l j from .inl ⟨hx.1,hi.le⟩)]
    exact hz.symU ⟨hx.1.le,hi.le⟩
  by_cases hi' : j < x
  · rw [indicator_of_mem (show π-x ∈ ends l j from
        .inl ⟨by linarith [hx.2],by linarith⟩),
        indicator_of_mem (show x ∈ ends l j from .inr ⟨hi',hx.2.le⟩)]
    have hr := hz.symU (show π-x ∈ Icc 0 l from ⟨by linarith [hx.2],by linarith⟩)
    rw [sub_sub_cancel] at hr;linarith
  have hu : x ∉ ends l j := by
    rintro (he'|he')
    · exact hn (le_antisymm he'.2 (not_lt.mp hi))
    exact hi' he'.1
  have hu' : π-x ∉ ends l j := by
    rintro (he'|he')
    · have ho := lt_of_le_of_ne (not_lt.mp hi') hn';linarith [he'.2]
    linarith [he'.1]
  rw [indicator_of_notMem hu,indicator_of_notMem hu',neg_zero]

structure Profile (α L : ℝ) (f : ℝ → ℝ) : Prop where
  lp : MemLp f 2 circ
  per : Per f
  bound : (∫ x, f x ^ 2 ∂circ) ≤ 1
  qm : Q f = L
  symm : ∀ᵐ x ∂hemi, f (-x) = f x
  anti : ∀ᵐ x ∂hemi, f (π-x) = -f x
  supp : ∀ᵐ x ∂hemi, f x = 0 ∨ cap α x = 1

lemma Tangent.profile (h : Tangent α c d) : ∃ g, Profile α (c+d*(2*π*α)) g := by
  obtain ⟨w,f,hw,_⟩ := h.attained
  have hv := hw.ae (wrap_eq _).symm (wrap_eq _).symm
  have hq := hv.qpos h.cp h.dp.le
  obtain ⟨p,r,ha⟩ := exists_axis hv (per_wrap _) hq
  obtain ⟨u,a,hfit⟩ := peak_of_win hv (per_wrap _) (per_wrap _) h.dp.le hq ha
  obtain ⟨l,j,hs⟩ := hfit.ends
  have ht := sqrt_pos.mpr (div_pos h.dp hq)
  have hm := h.size hv
  refine ⟨_,plusLp (per_wrap _) hv.feas.lp p,per_add (per_wrap _) _,?_,?_,?_,hs.anti ht,?_⟩
  · rw [circ_add (per_sq (per_wrap _))];exact hv.feas.bound
  · rw [Q_add (per_wrap _) hv.feas.lp,hv.eq,hm]
  · filter_upwards [hs.sides] with x hx
    exact hx.2.2.2.trans hx.2.2.1.symm
  filter_upwards [hs.sides,hs.caps ht hm] with x hx hc
  rw [hx.2.2.1,←hc.1,hx.1]
  by_cases hh : x ∈ ends l j <;> simp [hh]


lemma Profile.cos (h : Profile α L f) (n) : A f n = 2 * H f n := by
  rw [A,(pair_hemi h.per h.lp (coP n) (coM n) 0).2,H,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h.symm] with x hx
  rw [zero_add,zero_sub,co_neg,hx];ring

lemma Profile.sin (h : Profile α L f) (n) : B f n = 0 := by
  rw [B,(pair_hemi h.per h.lp (siP n) (siM n) 0).2]
  apply integral_eq_zero_of_ae
  filter_upwards [h.symm] with x hx
  simp [si_neg,hx]

lemma Profile.sq (h : Profile α L f) : 2*(∫ x, f x ^ 2 ∂hemi) ≤ 1 := by
  have hm := h.bound
  rw [split_circ (per_sq h.per) h.lp.integrable_sq 0] at hm
  simp only [zero_add,zero_sub] at hm
  rwa [integral_congr_ae (show (fun x => f (-x)^2) =ᵐ[hemi] fun x => f x^2 from
    h.symm.mono (fun _ hx => congrArg (·^2) hx)),←two_mul] at hm

lemma Profile.vanish (h : Profile α L f) (n : ℕ) (hn : ¬Even n) : A f n = 0 := by
  have ht : Even (n+1) := (Nat.not_even_iff_odd.mp hn).add_one
  have hh := segRev (fun x => f x*co n x) pi_pos.le π
  rw [sub_self,sub_zero] at hh
  have hi : H f n = -H f n := by
    unfold H;apply hh.trans;rw [←integral_neg]
    apply integral_congr_ae
    filter_upwards [h.anti] with x hx
    rw [hx,co_sub,co_pi,si_pi,ht.neg_one_pow];ring
  rw [h.cos];linarith

def oddPart (N : ℕ) := (Finset.range N).filter Even
def traceP (s : Finset ℕ) (a : ℕ → ℝ) (x : ℝ) := ∑ n ∈ s, a n * co n x
def traceE (s : Finset ℕ) (a : ℕ → ℝ) := ∑ n ∈ s, fr n * a n ^ 2
def amp (f : ℝ → ℝ) (n : ℕ) := A f n / fr n
lemma traceC (s a) : Continuous (traceP s a) :=
  continuous_finsetSum _ fun n _ => continuous_const.mul (coC _)

lemma Profile.value (h : Profile α L f) (N) :
    traceE (oddPart N) (amp f) = ∑ n ∈ Finset.range N, qt f n := by
  rw [traceE,oddPart,Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro n _
  rw [amp,qt,pw,h.sin]
  split
  · have hp := fr_pos n;field_simp;ring
  · rename_i hn;simp [h.vanish _ hn]

end
end SN

/-! ## Boundary mass of the finite truncations -/

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace


variable {α L : ℝ} {f : ℝ → ℝ}

lemma Profile.trace (h : Profile α L f) (s) :
    2 * (∫ x, f x * traceP s (amp f) x ∂hemi) = traceE s (amp f) := by
  simp only [traceP,Finset.mul_sum]
  rw [integral_finsetSum _ (fun n _ => intPair (toHemi h.lp)
      (toHemi ((coM n).const_mul _))),Finset.mul_sum,traceE]
  refine Finset.sum_congr rfl ?_
  intro n _
  simp_rw [mul_left_comm (f _) (amp _ _),integral_const_mul]
  change 2*(amp f n*H f n) = _
  rw [amp,h.cos]
  have hp := fr_pos n;field_simp

lemma capM (α) : Measurable (cap α) :=
  Measurable.ite ((measurableSet_le measurable_id measurable_const).union
    (measurableSet_le (measurable_const.sub measurable_id) measurable_const))
    measurable_const measurable_const

lemma capSq (α x) : cap α x ^ 2 = cap α x := by unfold cap;split <;> norm_num

lemma capLp (α : ℝ) : MemLp (cap α) 2 hemi := by
  apply (memLp_const (μ := hemi) (p := 2) (1:ℝ)).mono (capM α).aestronglyMeasurable
  filter_upwards with x;unfold cap;split <;> simp

lemma Profile.lower (h : Profile α L f) (s) :
    traceE s (amp f) ^ 2 ≤ 2*(∫ x, cap α x * traceP s (amp f) x ^ 2 ∂hemi) := by
  let p := traceP s (amp f)
  have hc := cs (toHemi h.lp) (mulCont (capLp α) (traceC s (amp f)))
  have hh : (∫ x, f x * (cap α x * p x) ∂hemi) = ∫ x, f x * p x ∂hemi := by
    apply integral_congr_ae
    filter_upwards [h.supp] with x hx
    rcases hx with hx|hx <;> simp [hx]
  change (∫ x, f x * (cap α x * p x) ∂hemi) ^ 2 ≤ _ * ∫ x, (cap α x * p x) ^ 2 ∂hemi at hc
  simp_rw [hh,mul_pow,capSq] at hc
  have hi := h.trace s
  have hn : 0 ≤ ∫ x, cap α x * p x ^ 2 ∂hemi := by
    apply integral_nonneg;intro x;change 0 ≤ cap α x * p x ^ 2;rw [←capSq];positivity
  change 2 * (∫ x, f x * p x ∂hemi) = traceE s (amp f) at hi
  change _ ≤ 2 * ∫ x, cap α x * p x ^ 2 ∂hemi
  rw [← hi]
  linarith only [hc,mul_le_mul_of_nonneg_right h.sq hn]

lemma Profile.limit (h : Profile α L f) :
    Tendsto (fun N => traceE (oddPart N) (amp f)) atTop (𝓝 L) := by
  simp_rw [h.value]
  rw [← h.qm]
  exact (sum_qt h.lp).hasSum.tendsto_sum_nat

end
end SN

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/75ee8d02e9ea00c721c13f1fd1b8d0ffbc87ee8c/proofs/disk-minimization-conjecture-odd-stecklov-neumann.R1.H2.lean (via LTS Wiki)
-- Credit: @amp2600
-- Adapted from the LTS proof of R1.H2 by @amp2600.
section
open Finset
open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
open scoped ENNReal Polynomial
namespace SN.Tuple
noncomputable section
open Polynomial.Chebyshev
variable {m : ℕ}

def series (c : Fin m → ℝ) : ℝ[X] := ∑ i, c i • T ℝ i.val

lemma series_ne {c : Fin m → ℝ} (hc : c ≠ 0) : series c ≠ 0 := by
  have hne : (univ.filter (fun i => c i ≠ 0)).Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hc
    exact ⟨i, mem_filter.mpr ⟨mem_univ i,hi⟩⟩
  obtain ⟨i,hi,hmax⟩ := exists_max_image _ Fin.val hne
  have hci := (mem_filter.mp hi).2
  have h : (series c).coeff i.val ≠ 0 := by
    rw [series, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    rw [sum_eq_single i, Polynomial.coeff_smul]
    · have h₁ := Polynomial.leadingCoeff_ne_zero.mpr (T_ne_zero ℝ (i.val : ℤ))
      rw [Polynomial.leadingCoeff, natDegree_T] at h₁
      exact mul_ne_zero hci h₁
    · intro j _ hji
      by_cases hz : c j = 0
      · simp [hz]
      have hj := hmax j (mem_filter.mpr ⟨mem_univ _, hz⟩)
      have hlt : (T ℝ (j.val : ℤ)).natDegree < i.val := by
        rw [natDegree_T, Int.natAbs_natCast]
        exact lt_of_le_of_ne hj (fun e => hji (Fin.ext e))
      rw [Polynomial.coeff_smul, Polynomial.coeff_eq_zero_of_natDegree_lt hlt, smul_zero]
    · simp
  intro e
  simp [e] at h

lemma cos_fiber (v : ℝ) : {x : ℝ | Real.cos x = v}.Countable := by
  by_cases hex : ∃ u, Real.cos u = v
  · obtain ⟨u,rfl⟩ := hex
    refine ((Set.countable_range (fun k : ℤ => 2*k*Real.pi + u)).union
      (Set.countable_range (fun k : ℤ => 2*k*Real.pi - u))).mono ?_
    intro x hx
    obtain ⟨k,h|h⟩ := Real.cos_eq_cos_iff.mp (show Real.cos u = Real.cos x from Eq.symm hx)
    · exact Or.inl ⟨k,h.symm⟩
    · exact Or.inr ⟨k,h.symm⟩
  · exact Set.countable_empty.mono (fun x hx => (hex ⟨x,hx⟩).elim)

lemma eval_cont (p : TrigPoly) : Continuous (trigEval p) := by
  unfold trigEval Finsupp.sum
  fun_prop

lemma eval_mix (u : Fin m → TrigPoly) (c : Fin m → ℝ) (x : ℝ) :
    trigEval (∑ i, c i • u i) x = ∑ i, c i * trigEval (u i) x := by
  let C := Finsupp.linearCombination ℝ (fun n : ℕ => Real.cos (n*x))
  let S := Finsupp.linearCombination ℝ (fun n : ℕ => Real.sin (((n+1 : ℕ):ℝ)*x))
  have he (p : TrigPoly) : trigEval p x = C p.1 + S p.2 := by
    simp [C, S, trigEval, Finsupp.linearCombination_apply]
  simp only [he, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
    map_sum, map_smul, smul_eq_mul, mul_add, sum_add_distrib]

def family (j : Fin m) : TrigPoly := (Finsupp.single j.val 1, 0)

lemma eval_series (c : Fin m → ℝ) (x : ℝ) :
    trigEval (∑ i, c i • family i) x = (series c).eval (Real.cos x) := by
  rw [eval_mix, series, Polynomial.eval_finsetSum]
  apply sum_congr rfl
  intro i _
  simp [family, trigEval, Finsupp.sum_single_index, Polynomial.eval_smul, T_real_cos]

lemma pos (Γ : Set ℝ) (hs : Γ ⊆ Set.Ico 0 (2*Real.pi)) (hg : volume Γ ≠ 0)
    (c : Fin m → ℝ) (hc : c ≠ 0) : 0 < bdryL2 Γ (∑ i, c i • family i) := by
  let p := ∑ i, c i • family i
  have hz : {x : ℝ | trigEval p x = 0}.Countable := by
    have hs' := ((series c).roots.toFinset.finite_toSet.countable).biUnion
      (fun a _ => cos_fiber a)
    apply hs'.mono
    intro x hx
    refine Set.mem_iUnion₂.mpr ⟨Real.cos x, ?_, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (series_ne hc)]
    exact (eval_series c x).symm.trans hx
  have hf : IntegrableOn (fun x => (trigEval p x)^2) Γ := by
    exact ((eval_cont p).pow 2).continuousOn.integrableOn_Icc.mono_set
      (hs.trans Set.Ico_subset_Icc_self)
  have hn : 0 ≤ (fun x => (trigEval p x)^2) := fun _ => sq_nonneg _
  unfold bdryL2
  refine lt_of_le_of_ne (integral_nonneg hn) fun h => ?_
  have h0 := (integral_eq_zero_iff_of_nonneg hn hf).mp h.symm
  have h1 : ∀ᵐ x ∂volume.restrict Γ, trigEval p x ≠ 0 :=
    ae_iff.mpr (by simpa using hz.measure_zero (volume.restrict Γ))
  have : NeZero (volume.restrict Γ) := ⟨by
    intro e
    exact hg (by simpa using congrArg (fun μ : Measure ℝ => μ Set.univ) e)⟩
  obtain ⟨x, hx, hx'⟩ := (h0.and h1).exists
  exact hx' (sq_eq_zero_iff.mp hx)

lemma boundary_cont (u : Fin m → TrigPoly)
    (Γ : Set ℝ) (hs : Γ ⊆ Set.Ico 0 (2*Real.pi)) :
    Continuous (fun c : Fin m → ℝ => bdryL2 Γ (∑ i, c i • u i)) := by
  have he (c : Fin m → ℝ) : bdryL2 Γ (∑ i, c i • u i) =
      ∑ i, ∑ j, (c i * c j) * ∫ x in Γ, trigEval (u i) x * trigEval (u j) x := by
    have hi (i j : Fin m) : IntegrableOn (fun x =>
        c i * c j * (trigEval (u i) x * trigEval (u j) x)) Γ := by
      have h := (continuous_const (y := c i*c j)).mul ((eval_cont (u i)).mul (eval_cont (u j)))
      exact h.continuousOn.integrableOn_Icc.mono_set (hs.trans Set.Ico_subset_Icc_self)
    unfold bdryL2
    simp_rw [eval_mix, sq, sum_mul_sum, mul_mul_mul_comm (c _) (trigEval _ _) (c _)]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
    apply sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => hi i j)]
    exact sum_congr rfl (fun j _ => integral_const_mul _ _)
  simp_rw [he]
  fun_prop

lemma wt_cont (u : Fin m → ℕ →₀ ℝ) (w : ℕ → ℝ) :
    Continuous (fun c : Fin m → ℝ =>
      (∑ i, c i • u i).sum (fun n a => w n * a^2)) := by
  let S := univ.biUnion (fun i => (u i).support)
  have hs (c : Fin m → ℝ) : (∑ i, c i • u i).support ⊆ S := by
    intro n hn
    by_contra h
    have hzero (i) : u i n = 0 := by
      by_contra hi
      exact h (mem_biUnion.mpr ⟨i, mem_univ _, Finsupp.mem_support_iff.mpr hi⟩)
    exact Finsupp.mem_support_iff.mp hn (by simp [Finsupp.finsetSum_apply, hzero])
  have eq (c : Fin m → ℝ) := Finsupp.sum_of_support_subset _ (hs c)
    (fun n a => w n * a^2) (by simp)
  simp_rw [eq, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  fun_prop

lemma energy_cont (u : Fin m → TrigPoly) :
    Continuous (fun c : Fin m → ℝ => dirichletEnergy (∑ i, c i • u i)) := by
  simp only [dirichletEnergy, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd]
  exact continuous_const.mul ((wt_cont (fun i => (u i).1) (fun n => n)).add
    (wt_cont (fun i => (u i).2) (fun n => ((n+1 : ℕ):ℝ))))

lemma wt_scale (u : ℕ →₀ ℝ) (w : ℕ → ℝ) (r : ℝ) :
    (r • u).sum (fun n a => w n * a^2) = r^2 * u.sum (fun n a => w n * a^2) := by
  rw [Finsupp.sum_smul_index (by simp), Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  exact sum_congr rfl (fun i _ => by ring)

lemma scaling (Γ : Set ℝ) (u : Fin m → TrigPoly) (c : Fin m → ℝ)
    {r : ℝ} (hr : r ≠ 0) :
    dirichletEnergy (∑ i, (r • c) i • u i) / bdryL2 Γ (∑ i, (r • c) i • u i) =
    dirichletEnergy (∑ i, c i • u i) / bdryL2 Γ (∑ i, c i • u i) := by
  have he (p : TrigPoly) : dirichletEnergy (r • p) = r^2 * dirichletEnergy p := by
    unfold dirichletEnergy
    rw [Prod.smul_fst, Prod.smul_snd, wt_scale p.1 (fun n => n),
      wt_scale p.2 (fun n => ((n+1 : ℕ) : ℝ))]
    ring
  have hB : bdryL2 Γ (∑ i, (r • c) i • u i) = r^2 * bdryL2 Γ (∑ i, c i • u i) := by
    unfold bdryL2
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [eval_mix, eval_mix, ← mul_pow]
    simp [Finset.mul_sum, mul_assoc]
  rw [hB]
  have he' : ∑ i, (r • c) i • u i = r • ∑ i, c i • u i := by
    simp [Finset.smul_sum, smul_smul]
  rw [he', he, mul_div_mul_left _ _ (pow_ne_zero 2 hr)]
end
end SN.Tuple

theorem SN.tuple_exists : ∀ (k : ℕ), 3 ≤ k → Odd k → ∀ α : ℝ, 0 < α → α < 1 →     ∀ Γ : Set ℝ, Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) → MeasurableSet Γ →     volume Γ = ENNReal.ofReal (2 * Real.pi * α) →     (∃ u : Fin (k + 1) → TrigPoly, (∀ c : Fin (k + 1) → ℝ, c ≠ 0 → 0 < bdryL2 Γ (∑ j, c j • u j))) ∧     ∀ u : Fin (k + 1) → TrigPoly, (∀ c : Fin (k + 1) → ℝ, c ≠ 0 → 0 < bdryL2 Γ (∑ j, c j • u j)) →       BddAbove {r : ℝ | ∃ c : Fin (k + 1) → ℝ, c ≠ 0 ∧         r = dirichletEnergy (∑ j : Fin (k + 1), c j • u j) /         bdryL2 Γ (∑ j : Fin (k + 1), c j • u j)} := by
  intro k _ _ α hα _ Γ hs _ hv
  constructor
  · refine ⟨SN.Tuple.family, SN.Tuple.pos Γ hs ?_⟩
    rw [hv]
    exact ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  intro u hu
  let Q := fun c : Fin (k+1) → ℝ =>
    dirichletEnergy (∑ i, c i • u i) / bdryL2 Γ (∑ i, c i • u i)
  have hQ : ContinuousOn Q (Metric.sphere 0 1) := by
    refine (SN.Tuple.energy_cont u).continuousOn.div
      (SN.Tuple.boundary_cont u Γ hs).continuousOn ?_
    intro c hc
    exact (hu c (by rintro rfl; simp at hc)).ne'
  refine ((isCompact_sphere _ _).bddAbove_image hQ).mono ?_
  rintro _ ⟨c,hc,rfl⟩
  refine ⟨‖c‖⁻¹ • c, ?_, SN.Tuple.scaling Γ u c (inv_ne_zero (norm_ne_zero_iff.mpr hc))⟩
  rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc)]

end

/-! ## Polynomials and their Dirichlet-to-Neumann images -/

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann


lemma poly (p : TrigPoly) :
    ∃ (s : Finset ℕ) (a b : ℕ → ℝ) (v : ℝ),
      (∀ x, trigEval p x = v + trig s a b x) ∧
      dirichletEnergy p = π * ∑ n ∈ s, fr n * (a n ^2 + b n ^2) := by
  obtain ⟨N,hN⟩ := Finset.exists_nat_subset_range (p.1.support ∪ p.2.support)
  have hs : p.1.support ⊆ Finset.range (N+1) :=
    (Finset.subset_union_left.trans hN).trans (Finset.range_mono (Nat.le_succ _))
  have ht : p.2.support ⊆ Finset.range N := Finset.subset_union_right.trans hN
  refine ⟨Finset.range N,fun n => p.1 (n+1),p.2,p.1 0,?_,?_⟩
  · intro x
    rw [trigEval,Finsupp.sum_of_support_subset _ hs _ (by simp),
      Finsupp.sum_of_support_subset _ ht _ (by simp),Finset.sum_range_succ',trig,
      Finset.sum_add_distrib]
    simp only [co,si,fr,Nat.cast_zero,zero_mul,cos_zero,mul_one];ring
  · rw [dirichletEnergy,Finsupp.sum_of_support_subset _ hs _ (by simp),
      Finsupp.sum_of_support_subset _ ht _ (by simp),Finset.sum_range_succ']
    simp only [fr,Nat.cast_zero,zero_mul,add_zero,mul_add,Finset.sum_add_distrib]

lemma energy_nn (p : TrigPoly) : 0 ≤ dirichletEnergy p := by
  obtain ⟨s,a,b,v,_,he⟩ := poly p
  rw [he]; exact mul_nonneg pi_pos.le
    (Finset.sum_nonneg fun n _ => mul_nonneg (fr_pos _).le (by positivity))

lemma polyP (p : TrigPoly) : Per (trigEval p) := by
  obtain ⟨s,a,b,v,h,_⟩ := poly p
  intro x;rw [h,h,trigP]

def evalLin (x : ℝ) : TrigPoly →ₗ[ℝ] ℝ :=
  ((Finsupp.linearCombination ℝ (fun n : ℕ => cos (n*x))).comp
    (LinearMap.fst ℝ _ _)) + ((Finsupp.linearCombination ℝ (fun n : ℕ => si n x)).comp
    (LinearMap.snd ℝ _ _))

lemma toEval (p : TrigPoly) (x : ℝ) : trigEval p x = evalLin x p := by
  simp [evalLin, trigEval,Finsupp.linearCombination_apply,si,fr]

structure Tone (u z : ℝ → ℝ) : Prop where
  repr : ∃ p : TrigPoly, trigEval p = u
  cont : Continuous z
  mean : ∫ x, z x ∂circ = 0
  cos : ∀ n, A z n = fr n * A u n
  sin : ∀ n, B z n = fr n * B u n

variable {u z : ℝ → ℝ}
lemma Tone.eval (h : Tone u z) : Continuous u := by
  obtain ⟨p,rfl⟩ := h.repr;exact Tuple.eval_cont _

lemma Tone.energy (h : Tone u z) (p : TrigPoly) (hp : trigEval p = u) :
    dirichletEnergy p = ∫ x, u x * z x ∂circ := by
  obtain ⟨s,a,b,v,he,hd⟩ := poly p
  rw [hp] at he
  simp_rw [he,add_mul]
  rw [integral_add ((contInt h.cont).const_mul _) (intPair (contLp (trigC _ _ _)) (contLp h.cont)),
    integral_const_mul,h.mean,mul_zero,zero_add,trig_pair (contLp h.cont),hd,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [h.cos,h.sin]
  have hA : A u n = π*a n := by
    unfold A;simp_rw [he,add_mul]
    rw [integral_add ((int_two (coM _)).const_mul _) (intPair (contLp (trigC _ _ _)) (coM _)),
      integral_const_mul,int_co,mul_zero,zero_add,← A,trigA,if_pos hn]
  have hB : B u n = π*b n := by
    unfold B;simp_rw [he,add_mul]
    rw [integral_add ((int_two (siM _)).const_mul _) (intPair (contLp (trigC _ _ _)) (siM _)),
      integral_const_mul,int_si,mul_zero,zero_add,← B,trigB,if_pos hn]
  rw [hA,hB];ring

end
end SN

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann


variable {u z v w : ℝ → ℝ}

lemma Tone.add (hu : Tone u z) (hv : Tone v w) :
    Tone (fun x => u x+v x) (fun x => z x+w x) := by
  refine ⟨?_,hu.cont.add hv.cont,?_,?_,?_⟩
  · obtain ⟨p,rfl⟩ := hu.repr;obtain ⟨q,rfl⟩ := hv.repr
    refine ⟨p+q,?_⟩;ext x;simp only [toEval,map_add]
  · rw [integral_add (contInt hu.cont) (contInt hv.cont),hu.mean,hv.mean,zero_add]
  · intro n
    have he (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
        A (fun x => f x+g x) n = A f n+A g n := by
      simp only [A,add_mul,integral_add (intPair (contLp hf) (coM n)) (intPair (contLp hg) (coM n))]
    rw [he z w hu.cont hv.cont,he u v hu.eval hv.eval,hu.cos,hv.cos,mul_add]
  intro n
  have he (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
      B (fun x => f x+g x) n = B f n+B g n := by
    simp only [B,add_mul,integral_add (intPair (contLp hf) (siM n)) (intPair (contLp hg) (siM n))]
  rw [he z w hu.cont hv.cont,he u v hu.eval hv.eval,hu.sin,hv.sin,mul_add]

lemma Tone.mul (h : Tone u z) (c : ℝ) :
    Tone (fun x => c*u x) (fun x => c*z x) := by
  refine ⟨?_,continuous_const.mul h.cont,?_,?_,?_⟩
  · obtain ⟨p,rfl⟩ := h.repr
    refine ⟨c • p,?_⟩;ext x;simp only [toEval,map_smul,smul_eq_mul]
  · rw [integral_const_mul,h.mean,mul_zero]
  · intro n
    simp only [A,mul_assoc,integral_const_mul]
    change c*A z n = fr n*(c*A u n)
    rw [h.cos,mul_left_comm]
  intro n
  simp only [B,mul_assoc,integral_const_mul]
  change c*B z n = fr n*(c*B u n)
  rw [h.sin,mul_left_comm]

lemma toneConst (c : ℝ) : Tone (fun _ => c) (fun _ => 0) := by
  refine ⟨⟨(Finsupp.single 0 c,0),?_⟩,continuous_const,integral_zero _ _,?_,?_⟩
  · ext x;simp [trigEval,Finsupp.sum_single_index]
  · intro n;simp [A,integral_const_mul,int_co]
  intro n;simp [B,integral_const_mul,int_si]

lemma toneSum {ι : Type} (s : Finset ι) (u z : ι → ℝ → ℝ) (h : ∀ i ∈ s, Tone (u i) (z i)) :
    Tone (fun x => ∑ i ∈ s, u i x) (fun x => ∑ i ∈ s, z i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using toneConst 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

lemma toneCo (m : ℕ) : Tone (co m) (fun x => fr m * co m x) := by
  refine ⟨⟨(Finsupp.single (m+1) 1,0),?_⟩,continuous_const.mul (coC _),?_,?_,?_⟩
  · ext x;simp [trigEval,Finsupp.sum_single_index,co,fr]
  · rw [integral_const_mul,int_co,mul_zero]
  · intro n;simp only [A,mul_assoc,integral_const_mul,int_cc];split <;> simp_all
  intro n;simp [B,mul_assoc,integral_const_mul,int_cs]

lemma toneSi (m : ℕ) : Tone (si m) (fun x => fr m * si m x) := by
  refine ⟨⟨(0,Finsupp.single m 1),?_⟩,continuous_const.mul (siC _),?_,?_,?_⟩
  · ext x;simp [trigEval,Finsupp.sum_single_index,si,fr]
  · rw [integral_const_mul,int_si,mul_zero]
  · intro n;simp [A,mul_assoc,integral_const_mul,int_sc]
  intro n;simp only [B,mul_assoc,integral_const_mul,int_ss];split <;> simp_all

end
end SN

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann


lemma modeCo {m : ℕ} (hm : 0 < m) :
    Tone (fun x => cos (m*x)) (fun x => m*cos (m*x)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  exact toneCo n

lemma modeSi {m : ℕ} (hm : 0 < m) :
    Tone (fun x => sin (m*x)) (fun x => m*sin (m*x)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  exact toneSi n

lemma Tone.eq {u z v w : ℝ → ℝ} (h : Tone u z) (he : ∀ x, u x = v x)
    (hf : ∀ x, z x = w x) : Tone v w := by rwa [←funext he,←funext hf]

lemma prodCo {a b : ℕ} (h : b < a) :
    Tone (fun x => cos (a*x) * cos (b*x)) (fun x =>
      (a*cos (a*x))*cos (b*x)+sin (a*x)*(-(b:ℝ)*sin (b*x))) := by
  have h' := (modeCo (m := a+b) (by omega)).add (modeCo (m := a-b) (by omega))
  apply (h'.mul (1/2)).eq <;> intro x <;>
    rw [Nat.cast_sub h.le,Nat.cast_add,add_mul _ _ x,sub_mul _ _ x,cos_add,cos_sub] <;> ring

lemma prodSi {a b : ℕ} (h : b < a) :
    Tone (fun x => cos (a*x) * sin (b*x)) (fun x =>
      (a*cos (a*x))*sin (b*x)+sin (a*x)*(b*cos (b*x))) := by
  have h' := (modeSi (m := a+b) (by omega)).add ((modeSi (m := a-b) (by omega)).mul (-1))
  apply (h'.mul (1/2)).eq <;> intro x <;>
    rw [Nat.cast_sub h.le,Nat.cast_add,add_mul _ _ x,sub_mul _ _ x,sin_add,sin_sub] <;> ring

end
end SN

/-! ## Orthogonality for a periodic weight -/

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann


variable {w : ℝ → ℝ} {r : ℕ} {T : ℝ}

lemma avg_zero (h : Per w) (hp : Function.Periodic w T) (hw : MemLp w 2 circ)
    {v : ℝ → ℝ} (hv : Per v) (hc : Continuous v) {a : ℝ} (ha : a ≠ 1)
    (he : ∀ x, v (T+x)+v (-T+x) = 2*a*v x) :
    (∫ x, w x * v x ∂circ) = 0 := by
  let I := ∫ x, w x*v x ∂circ
  have ht : 2*a*I = I+I := by
    unfold I
    have H : Per (fun x => w x*v x) := h.mul hv
    rw [←integral_const_mul,←circ_add H T]
    conv_rhs =>
      rhs
      rw [circ_add H,←circ_add H (-T)]
    rw [←integral_add (int_two (plusLp H (mulCont hw hc) T))
      (int_two (plusLp H (mulCont hw hc) (-T)))]
    apply integral_congr_ae
    filter_upwards with x
    have h₁ : w (T+x) = w x := by rw [add_comm,hp]
    have h₂ : w (-T+x) = w x := by rw [add_comm,←sub_eq_add_neg,hp.sub_eq]
    rw [h₁,h₂,←mul_add,he];ring
  change I = 0
  apply (mul_eq_zero.mp (show (a-1)*I = 0 by linarith only [ht])).resolve_left (sub_ne_zero.mpr ha)


lemma cosP' (l : ℤ) : Per (fun x => cos (l*x)) := by
  intro x;dsimp;rw [mul_add,cos_add_int_mul_two_pi]
lemma sinP' (l : ℤ) : Per (fun x => sin (l*x)) := by
  intro x;dsimp;rw [mul_add,sin_add_int_mul_two_pi]

lemma rot_zero (h : Per w) (hp : Function.Periodic w T) (hw : MemLp w 2 circ)
    (l : ℤ) (ht : 0 < T) (hl : |(l:ℝ)| * T < 2*π) (hn : l ≠ 0) :
    (∫ x, w x * cos (l*x) ∂circ) = 0 ∧ (∫ x, w x * sin (l*x) ∂circ) = 0 := by
  have ha : cos (l*T) ≠ 1 := by
    have h₁ : 0 < |(l:ℝ)| *T/2 := by positivity
    have hh := sin_pos_of_pos_of_lt_pi h₁ (by linarith)
    rw [←cos_abs,abs_mul,abs_of_pos ht]
    rw [show |(l:ℝ)| *T = 2*(|(l:ℝ)| *T/2) by ring,cos_two_mul']
    nlinarith [cos_sq_add_sin_sq (|(l:ℝ)| * T/2)]
  constructor
  · apply avg_zero h hp hw (cosP' _) (by fun_prop) ha
    intro x;rw [mul_add,mul_add,mul_neg,cos_add,cos_add,cos_neg,sin_neg];ring
  apply avg_zero h hp hw (sinP' _) (by fun_prop) ha
  intro x;rw [mul_add,mul_add,mul_neg,sin_add,sin_add,cos_neg,sin_neg];ring

structure Flat (r : ℕ) (w : ℝ → ℝ) : Prop where
  pos : 0 < r
  full : Per w
  lp : MemLp w 2 circ
  step : Function.Periodic w (π/r)

lemma Flat.low (h : Flat r w) (l : ℤ) (hl : |l| < 2*(r:ℤ)) :
    (∫ x, w x * cos (l*x) ∂circ) = (if l=0 then (∫ x, w x ∂circ) else 0) ∧
    (∫ x, w x * sin (l*x) ∂circ) = 0 := by
  by_cases he : l = 0
  · simp [he]
  have hp : 0 < (r:ℝ) := by exact_mod_cast h.pos
  rw [if_neg he]
  apply rot_zero h.full h.step h.lp l (by positivity) _ he
  have ht : |(l:ℝ)| < 2*(r:ℝ) := by exact_mod_cast hl
  rw [←mul_div_assoc,div_lt_iff₀ hp]
  nlinarith [mul_lt_mul_of_pos_right ht pi_pos]

end
end SN

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann


variable {w : ℝ → ℝ} {r : ℕ}

lemma two_mean {u v a b : ℝ → ℝ} (hw : MemLp w 2 circ)
    (ha : Continuous a) (hb : Continuous b)
    (he : ∀ x, u x*v x = (a x+b x)/2) :
    (∫ x, w x * (u x*v x) ∂circ) =
    ((∫ x, w x * a x ∂circ) + (∫ x, w x * b x ∂circ))/2 := by
  simp_rw [he,←mul_div_assoc,mul_add]
  rw [integral_div,integral_add (int_two (mulCont hw ha)) (int_two (mulCont hw hb))]

lemma Flat.cc (h : Flat r w) {a b : ℕ} (ha : a < r) (hb : b < r) :
    (∫ x, w x * (cos (a*x)*cos (b*x)) ∂circ) =
    ((if a=b then (∫ x, w x ∂circ) else 0) + (if a+b=0 then (∫ x, w x ∂circ) else 0))/2 := by
  have hm := (h.low (a-b) (by rw [abs_lt];omega)).1
  have hp := (h.low (a+b) (by rw [abs_lt];omega)).1
  rw [two_mean h.lp (a := fun x => cos ((↑((a:ℤ)-b):ℝ)*x))
      (b := fun x => cos ((↑((a:ℤ)+b):ℝ)*x)) (by fun_prop) (by fun_prop) ?_,hm,hp]
  · simp only [show ((a:ℤ)-b=0) = (a=b) from propext (by omega),
       show ((a:ℤ)+b=0) = (a+b=0) from propext (by omega)]
  intro x;push_cast;rw [sub_mul,add_mul,cos_sub,cos_add];ring

lemma Flat.ss (h : Flat r w) {a b : ℕ} (ha : a < r) (hb : b < r) (h₀ : 0 < a) :
    (∫ x, w x * (sin (a*x)*sin (b*x)) ∂circ) =
    (if a=b then (∫ x, w x ∂circ) else 0)/2 := by
  have hm := (h.low (a-b) (by rw [abs_lt];omega)).1
  have hp := (h.low (a+b) (by rw [abs_lt];omega)).1
  rw [two_mean h.lp (a := fun x => cos ((↑((a:ℤ)-b):ℝ)*x))
      (b := fun x => -cos ((↑((a:ℤ)+b):ℝ)*x)) (by fun_prop) (by fun_prop) ?_,hm]
  · simp_rw [mul_neg,integral_neg,hp,if_neg (show (a:ℤ)+b ≠ 0 by omega),
      show ((a:ℤ)-b=0) = (a=b) from propext (by omega),neg_zero,add_zero]
  intro x;push_cast;rw [sub_mul,add_mul,cos_sub,cos_add];ring

lemma Flat.sc (h : Flat r w) {a b : ℕ} (ha : a < r) (hb : b < r) :
    (∫ x, w x * (sin (a*x)*cos (b*x)) ∂circ) = 0 := by
  have hm := (h.low (a-b) (by rw [abs_lt];omega)).2
  have hp := (h.low (a+b) (by rw [abs_lt];omega)).2
  rw [two_mean h.lp (a := fun x => sin ((↑((a:ℤ)-b):ℝ)*x))
      (b := fun x => sin ((↑((a:ℤ)+b):ℝ)*x)) (by fun_prop) (by fun_prop) ?_,hm,hp]
  · norm_num
  intro x;push_cast;rw [sub_mul,add_mul,sin_sub,sin_add];ring

lemma Flat.cs (h : Flat r w) {a b : ℕ} (ha : a < r) (hb : b < r) :
    (∫ x, w x * (cos (a*x)*sin (b*x)) ∂circ) = 0 := by
  simp_rw [mul_comm (cos _),h.sc hb ha]

end
end SN

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann


abbrev Low (r : ℕ) := Fin r ⊕ Fin (r-1)

variable {w : ℝ → ℝ} {r : ℕ}
def low : Low r → ℝ → ℝ
  | .inl i => fun x => cos (i.val*x)
  | .inr j => si j.val
def lowD : Low r → ℝ → ℝ
  | .inl i => fun x => -(i.val:ℝ)*sin (i.val*x)
  | .inr j => fun x => fr j.val * co j.val x
def factor : Low r → ℝ
  | .inl i => if i.val=0 then 1 else 1/2
  | .inr _ => 1/2

lemma lowC (i : Low r) : Continuous (low i) := by
  cases i <;> simp only [low] <;> first | apply siC | fun_prop
lemma lowDC (i : Low r) : Continuous (lowD i) := by
  cases i <;> simp only [lowD,co] <;> fun_prop
lemma factor_pos (i : Low r) : 0 < factor i := by
  cases i <;> simp only [factor] <;> first | norm_num1;done | split <;> norm_num

lemma low2 (h : Flat r w) (i j : Low r) :
    (∫ x, w x * (low i x * low j x) ∂circ) =
    if i=j then factor i * (∫ x, w x ∂circ) else 0 := by
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      rw [low,low,h.cc i.isLt j.isLt]
      by_cases he : i = j
      · subst j
        by_cases hi : i.val=0
        · simp [factor,hi]
        simp [factor,hi];ring
      have hv : i.val ≠ j.val := fun hv => he (Fin.ext hv)
      have ha : i.val+j.val ≠ 0 := by omega
      rw [if_neg hv,if_neg ha,if_neg (by simpa using he)];ring
    | inr j =>
      simp only [low,si,fr,h.cs i.isLt (show j.val+1 < r by omega),reduceCtorEq,if_false]
  | inr i =>
    cases j with
    | inl j =>
      simp only [low,si,fr,h.sc (show i.val+1 < r by omega) j.isLt,reduceCtorEq,if_false]
    | inr j =>
      simp only [low,si,fr,h.ss (show i.val+1 < r by omega) (show j.val+1 < r by omega)
          (by omega),factor,Sum.inr.injEq,Nat.add_right_cancel_iff,Fin.val_inj]
      split <;> ring

lemma lowCross (h : Flat r w) (hm : (∫ x, w x ∂circ)=0) (i j : Low r) :
    (∫ x, w x * (low i x * SN.lowD j x) ∂circ) = 0 := by
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      simp only [low,SN.lowD,mul_left_comm (cos _) (-(j.val:ℝ)),
        mul_left_comm (w _) (-(j.val:ℝ)),integral_const_mul,h.cs i.isLt j.isLt,mul_zero]
    | inr j =>
      simp only [low,SN.lowD,mul_left_comm (cos _) (↑(j.val+1 : ℕ) : ℝ),mul_left_comm (w _) (↑(j.val+1 : ℕ) : ℝ),
        integral_const_mul,co,fr,h.cc i.isLt (show j.val+1 < r by omega),hm,ite_self]
      ring
  | inr i =>
    have hi : i.val+1 < r := by omega
    cases j with
    | inl j =>
      simp only [low,SN.lowD,si,mul_left_comm (sin _) (-(j.val:ℝ)),
        mul_left_comm (w _) (-(j.val:ℝ)),integral_const_mul,fr,h.ss hi j.isLt (by omega),
        hm,ite_self]
      ring
    | inr j =>
      simp only [low,SN.lowD,si,mul_left_comm (sin _) (↑(j.val+1 : ℕ) : ℝ),mul_left_comm (w _) (↑(j.val+1 : ℕ) : ℝ),
        integral_const_mul,co,fr,h.sc hi (show j.val+1 < r by omega),mul_zero]

end
end SN

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann


variable {u w : ℝ → ℝ} {r : ℕ}

lemma int_times {T : ℝ} (ht : 0 < T) (hp : Function.Periodic u T)
    (hu : Integrable u (seg 0 T)) (l : ℕ) :
    (∫ x in (0:ℝ)..l*T, u x) = l * (∫ x, u x ∂seg 0 T) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hi := hp.intervalIntegrable ht.ne' (t := 0)
      (by rw [zero_add];exact (segInt ht.le).mp hu)
    rw [Nat.cast_succ,add_mul,one_mul,
      ←intervalIntegral.integral_add_adjacent_intervals (hi 0 (l*T)) (hi (l*T) (l*T+T)),
      ih,hp.intervalIntegral_add_eq _ 0,zero_add,segI ht.le,add_mul,one_mul]

lemma dil (hp : Per u) (hu : Integrable u circ) (hr : 0 < r) :
    (∫ x, u (r*x) ∂circ) = ∫ x, u x ∂circ := by
  have h : 0 < (r:ℝ) := by exact_mod_cast hr
  rw [segI tau.le,intervalIntegral.integral_comp_mul_left u h.ne',mul_zero,int_times tau hp hu,
    smul_eq_mul,inv_mul_cancel_left₀ h.ne']

lemma dilP (hp : Per u) (r : ℕ) : Per (fun x => u (r*x)) := by
  intro x;dsimp only;rw [mul_add,hp.nat_mul r]

def Anti (r : ℕ) (u : ℝ → ℝ) : Prop := ∀ x, u (x+π/r) = -u x

lemma Anti.fullstep (h : Anti r u) : Function.Periodic u (2*(π/r)) := by
  intro x;rw [two_mul,←add_assoc,h,h,neg_neg]

lemma Anti.low (hp : Per u) (hu : MemLp u 2 circ) (hr : 0 < r) (h : Anti r u)
    (i : Low r) : (∫ x, u x * SN.low i x ∂circ) = 0 := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hh (n : ℕ) (hn : n < r) (hn' : 0 < n) :=
    rot_zero hp h.fullstep hu (n:ℤ) (by positivity) (by
      rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _),← mul_div_assoc,←mul_div_assoc,
        div_lt_iff₀ hr']
      have hh : (n:ℝ) < r := by exact_mod_cast hn
      nlinarith [mul_lt_mul_of_pos_right hh pi_pos]) (by omega)
  cases i with
  | inl j =>
    by_cases he : j.val=0
    · simp only [SN.low,he,Nat.cast_zero,zero_mul,cos_zero,mul_one]
      have hi := circ_add hp (π/r)
      simp_rw [add_comm (π / (r:ℝ)),show ∀ x, u (x+π/r) = -u x from h,integral_neg] at hi
      linarith only [hi]
    simpa only [SN.low,Int.cast_natCast] using (hh _ j.isLt (Nat.pos_of_ne_zero he)).1
  | inr j =>
    simpa only [SN.low,si,fr,Int.cast_natCast] using (hh (j.val+1) (by omega) (by omega)).2

end
end SN

/-! ## Dilation and multiplication by the low modes -/

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann


variable {r : ℕ}
def harm (s : Finset ℕ) (a : ℕ → ℝ) (x : ℝ) := ∑ n ∈ s, a n * si n x
def vel (a : ℕ → ℝ) (n : ℕ) := fr n * a n

lemma traceP_per (s a) : Per (traceP s a) := by
  intro x;unfold traceP;exact Finset.sum_congr rfl fun n _ => by rw [coP]
lemma harm_per (s a) : Per (harm s a) := by
  intro x;unfold harm;exact Finset.sum_congr rfl fun n _ => by rw [siP]
lemma harmC (s a) : Continuous (harm s a) := by
  exact continuous_finsetSum _ fun n _ => continuous_const.mul (siC n)

lemma traceP_pi (N a x) :
    traceP (oddPart N) a (x+π) = -traceP (oddPart N) a x := by
  rw [traceP,traceP,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl;intro n hn
  have ht : Even n := (Finset.mem_filter.mp hn).2
  rw [co_add,si_pi,co_pi,pow_succ,ht.neg_one_pow];ring

lemma harm_pi (N a x) :
    harm (oddPart N) a (x+π) = -harm (oddPart N) a x := by
  rw [harm,harm,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl;intro n hn
  have ht : Even n := (Finset.mem_filter.mp hn).2
  rw [si_add,si_pi,co_pi,pow_succ,ht.neg_one_pow];ring

lemma dil_anti {u : ℝ → ℝ} (hu : ∀ x, u (x+π) = -u x) (hr : 0 < r) :
    Anti r (fun x => u (r*x)) := by
  intro x;dsimp only;rw [mul_add,mul_div_cancel₀ _ (show (r:ℝ) ≠ 0 by positivity),hu]

lemma traceVel (s a) :
    (∫ x, traceP s a x * traceP s (vel a) x ∂circ) = π*traceE s a := by
  have hu (b) : traceP s b = trig s b 0 := by ext x;simp [traceP,trig]
  rw [hu,hu,trig_pair (contLp (trigC _ _ _)),traceE,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro n hn
  rw [trigA,if_pos hn,vel,Pi.zero_apply];ring

lemma traceHarm (s a) :
    (∫ x, traceP s a x * harm s a x ∂circ) = 0 := by
  have hu : traceP s a = trig s a 0 := by ext x;simp [traceP,trig]
  have hv : harm s a = trig s 0 a := by ext x;simp [harm,trig]
  rw [hu,hv,trig_pair (contLp (trigC _ _ _))]
  simp [trigA]

lemma prodLow (hr : 0 < r) (n : ℕ) (i : Low r) :
    Tone (fun x => co n (r*x) * low i x)
      (fun x => (r*fr n*co n (r*x))*low i x+si n (r*x)*lowD i x) := by
  have hk : r ≤ r*(n+1) := Nat.le_mul_of_pos_right r (Nat.succ_pos n)
  cases i with
  | inl j =>
    simpa only [Nat.cast_mul,co,si,low,lowD,fr,mul_assoc,mul_left_comm,mul_comm] using
      prodCo (a := r*(n+1)) (b := j.val) (by omega)
  | inr j =>
    simpa only [Nat.cast_mul,co,si,low,lowD,fr,mul_assoc,mul_left_comm,mul_comm] using
      prodSi (a := r*(n+1)) (b := j.val+1) (by omega)

lemma carrier (hr : 0 < r) (s : Finset ℕ) (a : ℕ → ℝ) (i : Low r) :
    Tone (fun x => traceP s a (r*x) * low i x)
      (fun x => (r * traceP s (vel a) (r*x))*low i x+harm s a (r*x)*lowD i x) := by
  have ht := toneSum s _ _ (fun n _ => (prodLow hr n i).mul (a n))
  apply ht.eq <;> intro x
  · simp only [traceP,Finset.sum_mul,mul_assoc]
  simp only [traceP,harm,Finset.mul_sum,Finset.sum_mul,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro n _;rw [vel];ring

end
end SN

/-! ## Description of the symmetric arcs and their rotations -/

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann


variable {r : ℕ} {α x φ : ℝ}

def comb (α : ℝ) := {x : ℝ | ∃ j : ℤ, |x-π*j| ≤ π*α/2}
def mask (α : ℝ) := (comb α).indicator (fun _ => (1:ℝ))
def teeth (r : ℕ) (α x : ℝ) := mask α (r*x)

lemma combM (α) : MeasurableSet (comb α) := by
  rw [comb,setOf_exists]
  exact MeasurableSet.iUnion (fun j => measurableSet_le (by fun_prop) measurable_const)

lemma maskStep (α) : Function.Periodic (mask α) π := by
  intro x
  have hh : x+π ∈ comb α ↔ x ∈ comb α := by
    constructor
    · rintro ⟨j,hj⟩
      refine ⟨j-1,?_⟩
      rwa [Int.cast_sub,Int.cast_one,show x-π*((j:ℝ)-1) = x+π-π*j by ring]
    rintro ⟨j,hj⟩
    refine ⟨j+1,?_⟩
    rwa [Int.cast_add,Int.cast_one,show x+π-π*((j:ℝ)+1) = x-π*j by ring]
  by_cases hx : x ∈ comb α
  · rw [mask,indicator_of_mem (hh.mpr hx),indicator_of_mem hx]
  rw [mask,indicator_of_notMem (mt hh.mp hx),indicator_of_notMem hx]

lemma maskP (α) : Per (mask α) := by
  simpa using (maskStep α).nat_mul 2

lemma maskH (α) (hx : x ∈ Icc 0 π) : mask α x = cap α x := by
  have he : x ∈ comb α ↔ x ≤ π*α/2 ∨ π-x ≤ π*α/2 := by
    constructor
    · rintro ⟨j,hj⟩
      rcases le_or_gt j 0 with h|h
      · left
        have ht : (j:ℝ) ≤ 0 := by exact_mod_cast h
        linarith [le_abs_self (x-π*j),mul_nonpos_of_nonneg_of_nonpos pi_pos.le ht]
      right
      have ht : 1 ≤ (j:ℝ) := by exact_mod_cast h
      linarith [neg_le_abs (x-π*j),mul_le_mul_of_nonneg_left ht pi_pos.le]
    rintro (h|h)
    · exact ⟨0,by simpa [abs_of_nonneg hx.1]⟩
    exact ⟨1,by simpa [abs_of_nonpos (sub_nonpos.mpr hx.2)] using h⟩
  simp only [mask,indicator,he,cap]

lemma maskLp (α) : MemLp (mask α) 2 hemi :=
  (memLp_const (1:ℝ)).indicator (combM α)

lemma teethFlat (hr : 0 < r) (α) : Flat r (teeth r α) := by
  refine ⟨hr,dilP (maskP _) _,?_,?_⟩
  · exact (memLp_const (1:ℝ)).indicator
      (show MeasurableSet ((fun x : ℝ => r*x) ⁻¹' comb α) from
        (combM _).preimage (by fun_prop))
  intro x;rw [teeth,teeth,mul_add,mul_div_cancel₀ _ (show (r:ℝ) ≠ 0 by positivity),maskStep]

lemma teeth_nn (r α x) : 0 ≤ teeth r α x :=
  indicator_nonneg (fun _ _ => zero_le_one) _

lemma mem_sym {m : ℕ} (hr : 0 < r) (hm : m = 2*r) (hx : x ∈ Ico 0 (2*π)) :
    x ∈ symArcs α m ↔ r*x ∈ comb α := by
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  change x ∈ Ico 0 (2*π) ∧ (∃ j : ℤ, _) ↔ (∃ j : ℤ, _)
  rw [and_iff_right hx,hm,Nat.cast_mul,Nat.cast_ofNat]
  apply exists_congr;intro j
  rw [←mul_le_mul_iff_right₀ hp,←abs_of_pos hp (a := (r:ℝ)),←abs_mul,abs_of_pos hp,
      show (r:ℝ)*(x-2*π*j/(2*r))=r*x-π*j by field_simp,
      show (r:ℝ)*(π*α/(2*r))=π*α/2 by field_simp]


lemma symM {m : ℕ} (hr : 0 < r) (hm : m = 2*r) (α) : MeasurableSet (symArcs α m) := by
  have he : symArcs α m = Ico 0 (2*π) ∩ ((fun x : ℝ => r*x) ⁻¹' comb α) := by
    ext x
    exact ⟨fun hx => ⟨hx.1,(mem_sym hr hm hx.1).mp hx⟩,fun hx => (mem_sym hr hm hx.1).mpr hx.2⟩
  rw [he]; exact measurableSet_Ico.inter ((combM _).preimage (by fun_prop))

lemma combPer (r : ℕ) (α) : Function.Periodic (fun x : ℝ => r*x ∈ comb α) (2*π) := by
  intro x
  have he (v : ℝ) : v ∈ comb α ↔ mask α v = 1 := by
    by_cases hv : v ∈ comb α <;> simp [mask,hv]
  exact propext ((he _).trans ((show mask α (r*(x+2*π)) = 1 ↔ mask α (r*x) = 1 by
    rw [mul_add,(maskP α).nat_mul r]).trans (he _).symm))

lemma mem_rot {m : ℕ} (hr : 0 < r) (hm : m = 2*r) (hx : x ∈ Ico 0 (2*π)) :
    x ∈ rotSet φ (symArcs α m) ↔ r*(x-φ) ∈ comb α := by
  have he (n : ℤ) : r*(x-φ+2*π*n) ∈ comb α ↔ r*(x-φ) ∈ comb α := by
    rw [mul_comm (2*π) (n:ℝ)]
    exact Iff.of_eq ((combPer r α).int_mul n (x-φ))
  constructor
  · rintro ⟨_,n,hn⟩
    exact (he n).mp ((mem_sym hr hm hn.1).mp hn)
  intro h
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico tau (x-φ) 0
  rw [zero_add,zsmul_eq_mul] at hn
  exact ⟨hx,-n,(mem_sym hr hm (by rw [Int.cast_neg,mul_neg,←sub_eq_add_neg,mul_comm (2*π)];exact hn)).mpr
    ((he (-n)).mpr h)⟩

lemma arc_int {Γ : Set ℝ} (hs : Γ ⊆ Ico 0 (2*π)) (hm : MeasurableSet Γ) (v : ℝ → ℝ) :
    (∫ x in Γ, v x) = ∫ x, Γ.indicator v x ∂circ := by
  unfold circ seg
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc.symm.trans Ioo_ae_eq_Ico),integral_indicator hm,Measure.restrict_restrict hm,
    inter_eq_self_of_subset_left hs]

lemma sym_int {m : ℕ} (hr : 0 < r) (hm : m = 2*r) (α) (v : ℝ → ℝ) :
    (∫ x in symArcs α m, v x) = ∫ x, teeth r α x * v x ∂circ := by
  rw [arc_int (fun _ hx => hx.1) (symM hr hm α)]
  apply integral_congr_ae
  filter_upwards [in_seg] with x hx
  have he := mem_sym (α := α) hr hm (Ioo_subset_Ico_self hx)
  by_cases hm' : r*x ∈ comb α
  · rw [indicator_of_mem (he.mpr hm'),teeth,mask,indicator_of_mem hm',one_mul]
  rw [indicator_of_notMem (mt he.mp hm'),teeth,mask,indicator_of_notMem hm',zero_mul]

end
end SN

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann


variable {r : ℕ} {α : ℝ}

lemma dil_half {u : ℝ → ℝ} (hp : Function.Periodic u π) (hu : Integrable u hemi)
    (hr : 0 < r) : (∫ x, u (r*x) ∂circ) = 2*(∫ x, u x ∂hemi) := by
  have h : 0 < (r:ℝ) := by exact_mod_cast hr
  rw [segI tau.le,intervalIntegral.integral_comp_mul_left u h.ne',mul_zero,
    show r*(2*π)=((2*r:ℕ):ℝ)*π by push_cast;ring,
    int_times pi_pos hp hu,smul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  field_simp

lemma teeth_pos (hr : 0 < r) (ha : 0 < α) (ha' : α < 1) :
    0 < ∫ x, teeth r α x ∂circ := by
  rw [show (∫ x, teeth r α x ∂circ) = 2*(∫ x, mask α x ∂hemi) from
    dil_half (maskStep _) (int_two (maskLp _)) hr]
  let l := π*α/2
  have hl : 0 < l := by unfold l;positivity
  have hu : l ≤ π := by unfold l;nlinarith [pi_pos]
  rw [seg_split hl.le hu (int_two (maskLp _))]
  have hj : (∫ x, mask α x ∂seg 0 l) = l := by
    apply Eq.trans _ (show (∫ _ : ℝ, (1:ℝ) ∂seg 0 l) = l by rw [segOne hl.le]; ring)
    apply integral_congr_ae
    filter_upwards [in_seg] with x hx
    rw [maskH _ ⟨hx.1.le,hx.2.le.trans hu⟩,cap,if_pos (.inl hx.2.le)]
  have hk : 0 ≤ ∫ x, mask α x ∂seg l π :=
    integral_nonneg (indicator_nonneg (fun _ _ => zero_le_one))
  linarith only [hj,hl,hk]

def active (r N : ℕ) (α : ℝ) (a : ℕ → ℝ) :=
  ∫ x, teeth r α x * traceP (oddPart N) a (r*x) ^ 2 ∂circ

lemma active_eq (hr : 0 < r) (N : ℕ) (α : ℝ) (a : ℕ → ℝ) :
    active r N α a = 2 * (∫ x, cap α x * traceP (oddPart N) a x ^ 2 ∂hemi) := by
  have hp : Function.Periodic (fun x => mask α x * traceP (oddPart N) a x ^ 2) π := by
    intro x;dsimp only;rw [maskStep,traceP_pi,neg_sq]
  refine (dil_half hp (int_two (mulCont (maskLp α) ((traceC _ _).pow 2))) hr).trans ?_
  congr 1
  apply integral_congr_ae
  filter_upwards [in_seg] with x hx
  rw [maskH α (Ioo_subset_Icc_self hx)]

end
end SN

/-! ## Diagonalization of the two forms on the trial frame -/

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann


variable {r : ℕ} {w : ℝ → ℝ} {k : ℕ} {a : ℕ → ℝ}

def trial (N : ℕ) (a : ℕ → ℝ) : Option (Low r) → ℝ → ℝ
  | none => fun _ => 1
  | some i => fun x => traceP (oddPart N) a (r*x) * low i x
def flux (N : ℕ) (a : ℕ → ℝ) : Option (Low r) → ℝ → ℝ
  | none => fun _ => 0
  | some i => fun x => (r*traceP (oddPart N) (vel a) (r*x))*low i x +
      harm (oddPart N) a (r*x)*lowD i x

lemma trial_tone (hr : 0 < r) (N) (a) (i : Option (Low r)) :
    Tone (trial N a i) (flux N a i) := by
  cases i with
  | none => exact toneConst 1
  | some i => exact carrier hr _ _ i

def trialM (N : ℕ) (a : ℕ → ℝ) (α : ℝ) : Option (Low r) → ℝ
  | none => ∫ x, teeth r α x ∂circ
  | some i => factor i * active r N α a
def trialE (N : ℕ) (a : ℕ → ℝ) : Option (Low r) → ℝ
  | none => 0
  | some i => factor i * (r*π*traceE (oddPart N) a)

lemma trial_meanzero (hr : 0 < r) (N a α) (i : Low r) :
    (∫ x, teeth r α x * (traceP (oddPart N) a (r*x) * low i x) ∂circ) = 0 := by
  have hw := teethFlat hr α
  have he := dil_anti (traceP_pi N a) hr
  have hz : Anti r (fun x => teeth r α x * traceP (oddPart N) a (r*x)) := by
    intro x;dsimp only;rw [hw.step,show traceP (oddPart N) a (r*(x+π/r)) =
      -traceP (oddPart N) a (r*x) from he x,mul_neg]
  simp_rw [←mul_assoc]
  exact hz.low (hw.full.mul (dilP (traceP_per _ _) r))
    (mulCont hw.lp ((traceC _ _).comp (continuous_const.mul continuous_id))) hr i

lemma trial_mass (hr : 0 < r) (N a α) (i j : Option (Low r)) :
    (∫ x, teeth r α x * (trial N a i x * trial N a j x) ∂circ) =
    if i=j then trialM N a α i else 0 := by
  cases i with
  | none =>
    cases j with
    | none => simp [trial,trialM]
    | some j => simpa [trial] using trial_meanzero hr N a α j
  | some i =>
    cases j with
    | none => simpa [trial] using trial_meanzero hr N a α i
    | some j =>
      have hw := teethFlat hr α
      let v := fun x : ℝ => traceP (oddPart N) a (r*x)
      have hV : Per v := dilP (traceP_per _ _) r
      have hv : Continuous v := (traceC _ _).comp (continuous_const.mul continuous_id)
      have he : Anti r v := dil_anti (traceP_pi N a) hr
      have hh : Flat r (fun x => teeth r α x * v x ^ 2) := by
        refine ⟨hr,hw.full.mul (per_sq hV),mulCont hw.lp (hv.pow 2),?_⟩
        intro x;dsimp only;rw [hw.step,he x,neg_sq]
      simp only [Option.some.injEq,trial,trialM]
      refine Eq.trans ?_ (low2 hh i j)
      apply integral_congr_ae
      filter_upwards with x;unfold v;ring


lemma flat_prod {f g : ℝ → ℝ} (hr : 0 < r) (ha : Anti r f) (hb : Anti r g)
    (hp : Per f) (hq : Per g) (hf : Continuous f) (hg : Continuous g) :
    Flat r (fun x => f x * g x) := by
  refine ⟨hr,hp.mul hq,contLp (hf.mul hg),?_⟩
  intro x;dsimp only;rw [ha x,hb x,neg_mul_neg]

set_option maxHeartbeats 600000 in
lemma trial_energy (hr : 0 < r) (N a) (i j : Option (Low r)) :
    (∫ x, trial N a i x * flux N a j x ∂circ) =
    if i=j then trialE N a i else 0 := by
  cases j with
  | none => cases i <;> simp [flux,trialE]
  | some j =>
    cases i with
    | none => simpa [trial] using (trial_tone hr N a (some j)).mean
    | some i =>
      let v := fun x : ℝ => traceP (oddPart N) a (r*x)
      let u := fun x : ℝ => traceP (oddPart N) (vel a) (r*x)
      let t := fun x : ℝ => harm (oddPart N) a (r*x)
      have hv : Continuous v := (traceC _ _).comp (continuous_const.mul continuous_id)
      have hu : Continuous u := (traceC _ _).comp (continuous_const.mul continuous_id)
      have ht : Continuous t := (harmC _ _).comp (continuous_const.mul continuous_id)
      have hh : Flat r (fun x => v x * u x) := flat_prod hr
        (dil_anti (traceP_pi N a) hr) (dil_anti (traceP_pi N (vel a)) hr)
        (dilP (traceP_per _ _) _) (dilP (traceP_per _ _) _) hv hu
      have hs : Flat r (fun x => v x * t x) := flat_prod hr
        (dil_anti (traceP_pi N a) hr) (dil_anti (harm_pi N a) hr)
        (dilP (traceP_per _ _) _) (dilP (harm_per _ _) _) hv ht
      have he : (∫ x, v x * u x ∂circ) = π*traceE (oddPart N) a :=
        (dil (u := fun x => traceP (oddPart N) a x * traceP (oddPart N) (vel a) x)
        ((traceP_per _ _).mul (traceP_per _ _)) (contInt ((traceC _ _).mul (traceC _ _))) hr).trans
        (traceVel _ _)
      have hz : (∫ x, v x * t x ∂circ) = 0 :=
        (dil (u := fun x => traceP (oddPart N) a x * harm (oddPart N) a x)
        ((traceP_per _ _).mul (harm_per _ _)) (contInt ((traceC _ _).mul (harmC _ _))) hr).trans
        (traceHarm _ _)
      have hg (x) : trial N a (some i) x * flux N a (some j) x =
          r * ((v x * u x) * (low i x * low j x)) + (v x * t x) * (low i x * lowD j x) := by
        simp only [trial,flux,v,u,t];ring
      simp_rw [hg]
      rw [integral_add ((int_two (mulCont (g:=fun x => low i x*low j x) hh.lp ((lowC i).mul (lowC j)))).const_mul _)
        (int_two (mulCont (g:=fun x => low i x*lowD j x) hs.lp ((lowC i).mul (lowDC j)))),
        integral_const_mul,low2 hh,lowCross hs hz,he,trialE]
      simp only [Option.some.injEq];split <;>ring

end
end SN

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann


lemma diagonal {ι : Type} [Fintype ι] [DecidableEq ι] {w : ℝ → ℝ}
    {f g : ι → ℝ → ℝ} {d : ι → ℝ}
    (hw : MemLp w 2 circ) (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i))
    (h : ∀ i j, (∫ x, w x * (f i x*g j x) ∂circ) = if i=j then d i else 0)
    (c : ι → ℝ) :
    (∫ x, w x * ((∑ i, c i * f i x) * (∑ j, c j * g j x)) ∂circ) =
    ∑ i, c i ^ 2 * d i := by
  have he (x) : w x * ((∑ i, c i * f i x) * (∑ j, c j * g j x)) =
      ∑ i, ∑ j, c i * c j * (w x * (f i x * g j x)) := by
    rw [Finset.sum_mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _;rw [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro j _;ring
  have hi (i j) : Integrable (fun x => c i*c j*(w x * (f i x * g j x))) circ :=
    (int_two (mulCont hw ((hf i).mul (hg j)))).const_mul _
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  apply Finset.sum_congr rfl;intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  simp only [integral_const_mul,h,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true,sq]

lemma eig_le {k : ℕ} {Γ : Set ℝ} (u : Fin (k+1) → TrigPoly)
    (hp : ∀ c : Fin (k+1) → ℝ, c ≠ 0 → 0 < bdryL2 Γ (∑ j, c j • u j)) :
    steklovEig k Γ ≤ rayleighMax k Γ u := by
  refine csInf_le ⟨0,?_⟩ ⟨u,hp,rfl⟩
  rintro _ ⟨v,hv,rfl⟩
  apply Real.sSup_nonneg
  rintro _ ⟨c,hc,rfl⟩
  exact div_nonneg (energy_nn _) (hv c hc).le

lemma diag_eig {k : ℕ} {Γ : Set ℝ} {w : ℝ → ℝ} {R : ℝ}
    {f g : Fin (k+1) → ℝ → ℝ} {e d : Fin (k+1) → ℝ}
    (hw : MemLp w 2 circ) (hint : ∀ v : ℝ → ℝ, (∫ x in Γ, v x) = ∫ x, w x * v x ∂circ)
    (ht : ∀ i, Tone (f i) (g i))
    (he : ∀ i j, (∫ x, f i x * g j x ∂circ) = if i=j then e i else 0)
    (hd : ∀ i j, (∫ x, w x * (f i x * f j x) ∂circ) = if i=j then d i else 0)
    (hp : ∀ i, 0 < d i) (hr : 0 ≤ R) (hu : ∀ i, e i ≤ R*d i) :
    steklovEig k Γ ≤ R := by
  choose p h using fun i => (ht i).repr
  have hm (c : Fin (k+1) → ℝ) :
      bdryL2 Γ (∑ j, c j • p j) = ∑ i, c i ^ 2 * d i := by
    rw [bdryL2,hint]
    simp_rw [Tuple.eval_mix,h,sq]
    simpa only [sq] using diagonal hw (fun i => (ht i).eval) (fun i => (ht i).eval) hd c
  have hb (c : Fin (k+1) → ℝ) (hc : c ≠ 0) : 0 < bdryL2 Γ (∑ j, c j • p j) := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hc
    rw [hm]
    exact Finset.sum_pos' (fun j _ => mul_nonneg (sq_nonneg _) (hp j).le)
      ⟨i,Finset.mem_univ _,mul_pos (sq_pos_of_ne_zero hi) (hp i)⟩
  refine (eig_le _ hb).trans (Real.sSup_le ?_ hr)
  rintro _ ⟨c,hc,rfl⟩
  apply (div_le_iff₀ (hb c hc)).mpr
  have ht' := toneSum Finset.univ _ _ (fun i _ => (ht i).mul (c i))
  rw [ht'.energy _ (by ext x;simp_rw [Tuple.eval_mix,h]),hm]
  have hh := diagonal (w := fun _ => 1) (d := e) (memLp_const (1:ℝ))
    (fun i => (ht i).eval) (fun i => (ht i).cont) (fun i j => by simpa using he i j) c
  simp only [one_mul] at hh
  rw [hh,Finset.mul_sum]
  apply Finset.sum_le_sum;intro i _
  rw [mul_left_comm R]
  exact mul_le_mul_of_nonneg_left (hu i) (sq_nonneg _)

end
end SN

/-! ## Upper bound for the symmetric configuration -/

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann


variable {k r N : ℕ} {α L c d : ℝ} {a : ℕ → ℝ} {f : ℝ → ℝ}

lemma trial_bound (hr : 0 < r) (hk : k+1 = 2*r) (ha : 0 < α) (ha' : α < 1)
    (he : 0 < traceE (oddPart N) a) (hc : traceE (oddPart N) a ^ 2 ≤ active r N α a) :
    steklovEig k (symArcs α (k+1)) ≤ r*π / traceE (oddPart N) a := by
  let l : Fin (k+1) ≃ Option (Low r) := Fintype.equivOfCardEq (by
    simp only [Low,Fintype.card_fin,Fintype.card_option,Fintype.card_sum];omega)
  refine diag_eig (e := fun i => trialE N a (l i)) (d := fun i => trialM N a α (l i))
    (teethFlat hr α).lp (sym_int hr hk α)
    (fun i => trial_tone hr N a (l i)) ?_ ?_ ?_ (by positivity) ?_
  · intro i j;simpa only [EmbeddingLike.apply_eq_iff_eq] using trial_energy hr N a (l i) (l j)
  · intro i j;simpa only [EmbeddingLike.apply_eq_iff_eq] using trial_mass hr N a α (l i) (l j)
  · intro i
    cases l i with
    | none => exact teeth_pos hr ha ha'
    | some j => exact mul_pos (factor_pos j) ((pow_pos he 2).trans_le hc)
  intro i
  cases l i with
  | none =>
    exact mul_nonneg (by positivity) (teeth_pos hr ha ha').le
  | some j =>
    simp only [trialM,trialE]
    rw [mul_left_comm (_ / _)]
    apply mul_le_mul_of_nonneg_left _ (factor_pos _).le
    calc
      _ = (r*π / traceE (oddPart N) a) * traceE (oddPart N) a ^ 2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)

lemma Profile.upper (h : Profile α L f) (hr : 0 < r) (hk : k+1 = 2*r)
    (ha : 0 < α) (ha' : α < 1) (hl : 0 < L) :
    steklovEig k (symArcs α (k+1)) ≤ r*π/L := by
  refine le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_const_nhds.div h.limit hl.ne') ?_
  filter_upwards [h.limit.eventually (lt_mem_nhds hl)] with n hn
  exact trial_bound hr hk ha ha' hn (by rw [active_eq hr];exact h.lower _)

lemma Tangent.pos (h : Tangent α c d) (ha : 0 < α) : 0 < c + d*(2*π*α) :=
  add_pos h.cp (mul_pos h.dp (mul_pos tau ha))

lemma Tangent.upper (h : Tangent α c d) (hr : 0 < r) (hk : k+1 = 2*r)
    (ha : 0 < α) (ha' : α < 1) :
    steklovEig k (symArcs α (k+1)) ≤ r*π/(c+d*(2*π*α)) := by
  obtain ⟨f,hf⟩ := h.profile
  exact hf.upper hr hk ha ha' (h.pos ha)

end
end SN

/-! ## Completeness on the closed half circle -/

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann


variable {f : ℝ → ℝ}

lemma cos_powers (hf : Continuous f) (h₀ : (∫ x, f x ∂hemi)=0)
    (h : ∀ n, H f n = 0) (p : ℕ) (m : ℤ) :
    (∫ x, f x * cos x ^ p * cos (m*x) ∂hemi) = 0 := by
  induction p generalizing m with
  | zero =>
    have he (x : ℝ) : cos (m*x)=cos ((m.natAbs:ℝ)*x) := by
      cases m <;> simp [Int.cast_negSucc,neg_mul]
      rename_i k
      rw [show (-1:ℝ) + -(k:ℝ) = -(k+1:ℝ) by ring,neg_mul,cos_neg]
    simp_rw [pow_zero,mul_one,he]
    cases m.natAbs with
    | zero => simpa using h₀
    | succ n => exact h n
  | succ p ih =>
    have hh (n : ℤ) : Integrable (fun x => f x*cos x^p*cos (n*x)) hemi :=
      contInt (by fun_prop)
    have he (x : ℝ) : f x*cos x^(p+1)*cos (m*x) =
        (f x*cos x^p*cos ((↑(m+1:ℤ):ℝ)*x) + f x*cos x^p*cos ((↑(m-1:ℤ):ℝ)*x))/2 := by
      rw [Int.cast_add,Int.cast_sub,Int.cast_one,add_mul,sub_mul,one_mul,cos_add,cos_sub];ring
    simp_rw [he]
    rw [integral_div,integral_add (hh _) (hh _),ih,ih];ring

lemma cos_poly (hf : Continuous f) (h₀ : (∫ x, f x ∂hemi)=0)
    (h : ∀ n, H f n = 0) (p : Polynomial ℝ) :
    (∫ x, f x * p.eval (cos x) ∂hemi) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q ip iq =>
    simp_rw [Polynomial.eval_add,mul_add]
    rw [integral_add (contInt (f := fun x => f x * p.eval (cos x)) (hf.mul (p.continuous.comp continuous_cos)))
      (contInt (f := fun x => f x * q.eval (cos x)) (hf.mul (q.continuous.comp continuous_cos))),ip,iq,zero_add]
  | monomial n a =>
    have hh := cos_powers hf h₀ h n 0
    simp only [Int.cast_zero,zero_mul,cos_zero,mul_one] at hh
    simp only [Polynomial.eval_monomial,mul_left_comm (f _) a,integral_const_mul,hh,mul_zero]

lemma cos_complete (hf : Continuous f) (h₀ : (∫ x, f x ∂hemi)=0)
    (h : ∀ n, H f n = 0) : ∀ x ∈ Icc 0 π, f x = 0 := by
  have hi := contInt (a:=0) (b:=π) hf
  have hz : (∫ x, f x ^2 ∂hemi) = 0 := by
    apply le_antisymm _ (integral_nonneg fun _ => sq_nonneg _)
    have he (ε : ℝ) (hp : 0 < ε) : (∫ x, f x^2 ∂hemi) ≤ ε * (∫ x, |f x| ∂hemi) := by
      obtain ⟨q,hq⟩ := exists_polynomial_near_of_continuousOn (-1) 1 (f ∘ arccos)
        (hf.comp continuous_arccos).continuousOn ε hp
      rw [←sub_zero (∫ x, f x^2 ∂hemi),← cos_poly hf h₀ h q,
        ←integral_sub (contInt (f:=fun x => f x^2) (hf.pow 2)) (contInt (f := fun x => f x * q.eval (cos x)) (hf.mul (q.continuous.comp continuous_cos))),
        ←integral_const_mul]
      apply integral_mono_ae ((contInt (f:=fun x => f x^2) (hf.pow 2)).sub (contInt (f := fun x => f x * q.eval (cos x)) (hf.mul (q.continuous.comp continuous_cos))))
        (hi.abs.const_mul _)
      filter_upwards [in_seg] with x hx
      have hj := hq (cos x) ⟨neg_one_le_cos _,cos_le_one _⟩
      rw [Function.comp_apply,arccos_cos hx.1.le hx.2.le] at hj
      have hh := mul_le_mul_of_nonneg_right hj.le (abs_nonneg (f x))
      dsimp
      rw [←abs_mul] at hh
      linarith [neg_le_abs ((q.eval (cos x)-f x)*f x)]
    have ht : Tendsto (fun ε : ℝ => ε * (∫ x, |f x| ∂hemi)) (𝓝[>] 0) (𝓝 0) := by
      have hi' : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hi'.mul_const (∫ x, |f x| ∂hemi)
    exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun ε hε => he ε hε)
  have hq := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (contInt (f:=fun x => f x^2) (hf.pow 2))).mp hz
  have ha : f =ᵐ[volume.restrict (Icc 0 π)] fun _ => 0 := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    exact hq.mono fun _ hx => sq_eq_zero_iff.mp hx
  exact Measure.eqOn_of_ae_eq ha hf.continuousOn continuousOn_const (by
    rw [interior_Icc,closure_Ioo pi_pos.ne])

end
end SN

/-! ## The local derivative estimate -/

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann


variable {f v v' : ℝ → ℝ}

lemma h_bessel {u : ℕ → ℝ → ℝ} (hu : ∀ n, Continuous (u n))
    (ho : ∀ n m, (∫ x, u n x * u m x ∂hemi) = if n=m then π/2 else 0)
    (hf : MemLp f 2 hemi) (s : Finset ℕ) :
    2 * (∑ n ∈ s, (∫ x, f x * u n x ∂hemi)^2) ≤ π * (∫ x, f x^2 ∂hemi) := by
  let a := fun n => ∫ x, f x * u n x ∂hemi
  let F := fun x => ∑ n ∈ s, a n * u n x
  have hc : Continuous F := continuous_finsetSum _ fun n _ => continuous_const.mul (hu _)
  have he (g : ℝ → ℝ) (hg : MemLp g 2 hemi) :
      (∫ x, g x * F x ∂hemi) = ∑ n ∈ s, a n * (∫ x, g x * u n x ∂hemi) := by
    simp only [F,Finset.mul_sum]
    rw [integral_finsetSum _ (fun n _ => intPair hg ((contLp (hu _)).const_mul _))]
    apply Finset.sum_congr rfl
    intro n _;simp_rw [mul_left_comm (g _) (a n),integral_const_mul]
  have hi (n) (hn : n ∈ s) : (∫ x, F x*u n x ∂hemi) = π/2 * a n := by
    simp_rw [mul_comm (F _) (u n _),he _ (contLp (hu n)),ho,mul_ite,mul_zero]
    simp [hn,mul_comm]
  have hz : (∫ x, F x ^2 ∂hemi) = π/2*(∑ n ∈ s, a n^2) := by
    simp_rw [sq,he _ (contLp hc),Finset.mul_sum]
    apply Finset.sum_congr rfl;intro n hn;rw [hi n hn];ring
  have hh := cs hf (contLp hc)
  rw [he _ hf,hz] at hh
  let X := ∑ n ∈ s, a n^2
  change 2*X ≤ _
  have hk : X^2 ≤ (∫ x, f x ^ 2 ∂hemi) * (π/2*X) := by
    simpa only [X,a,sq] using hh
  by_cases ht : 0 < X
  · apply le_of_mul_le_mul_left _ ht;nlinarith only [hk]
  exact le_trans (by linarith : 2*X ≤ 0) (mul_nonneg pi_pos.le (integral_nonneg fun _ => sq_nonneg _))

def avgH (f : ℝ → ℝ) := ∫ x, f x ∂hemi

lemma mean_bessel (hf : MemLp f 2 hemi) (s : Finset ℕ) :
    avgH f ^2 + 2*(∑ n ∈ s, H f n^2) ≤ π*(∫ x, f x^2 ∂hemi) := by
  let c := avgH f / π
  let g := fun x => f x-c
  have hg : MemLp g 2 hemi := hf.sub (memLp_const _)
  have hh : ∀ n, H g n = H f n := by
    intro n;simp_rw [H,g,sub_mul]
    rw [integral_sub (intPair hf (contLp (coC _))) ((contInt (coC _)).const_mul _),
      integral_const_mul,int_hc,mul_zero,sub_zero]
  have he : (∫ x, g x ^ 2 ∂hemi) = (∫ x, f x^2 ∂hemi) - (avgH f)^2/π := by
    have hx (x) : g x ^2 = f x^2 - 2*c*f x + c^2 := by dsimp [g];ring
    simp_rw [hx]
    rw [integral_add (hf.integrable_sq.sub' ((int_two hf).const_mul _)) (integrable_const _),
      integral_sub hf.integrable_sq ((int_two hf).const_mul _),integral_const_mul,segOne pi_pos.le]
    unfold c avgH;field_simp;ring
  have hb : 2 * (∑ n ∈ s, H g n^2) ≤ π*(∫ x, g x^2 ∂hemi) :=
    h_bessel coC int_hcc hg s
  simp_rw [hh,he,mul_sub,mul_div_cancel₀ _ pi_pos.ne'] at hb
  linarith only [hb]

structure Smooth1 (v v' : ℝ → ℝ) : Prop where
  cont : Continuous v
  slope : Continuous v'
  deriv : ∀ x, HasDerivAt v (v' x) x

lemma Smooth1.coeff (h : Smooth1 v v') (n) : J v' n = -fr n * H v n := by
  have hh := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := v) (u' := v') (v := si n) (v' := fun x => fr n * co n x)
    (a := 0) (b := π) (fun x _ => h.deriv x) (fun x _ => der_si n x)
    (h.slope.intervalIntegrable _ _) ((continuous_const.mul (coC n)).intervalIntegrable _ _)
  rw [←segI pi_pos.le,←segI pi_pos.le,si_pi,si_zero] at hh
  simp_rw [mul_left_comm (v _) (fr n), integral_const_mul] at hh
  unfold J H;linarith only [hh]

lemma Smooth1.bessel (h : Smooth1 v v') (s : Finset ℕ) :
    2 * (∑ n ∈ s, (fr n * H v n) ^ 2) ≤ π*(∫ x, v' x ^ 2 ∂hemi) := by
  have hb : 2 * (∑ n ∈ s, J v' n ^2) ≤ π*(∫ x, v' x^2 ∂hemi) :=
    h_bessel siC int_hss (contLp h.slope) s
  simp only [h.coeff,neg_mul,neg_sq] at hb;exact hb

end
end SN

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann


variable {b : ℕ → ℝ} {f v v' : ℝ → ℝ}

def cosTerm (b : ℕ → ℝ) (n : ℕ) (x : ℝ) := b n * co n x
def cosRep (b : ℕ → ℝ) (x : ℝ) := ∑' n, cosTerm b n x

lemma cosBound (b n x) : ‖cosTerm b n x‖ ≤ |b n| := by
  rw [Real.norm_eq_abs,cosTerm,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (co_abs _ _)
lemma cosTermC (b n) : Continuous (cosTerm b n) := continuous_const.mul (coC _)
lemma cosRepC (hb : Summable (fun n => |b n|)) : Continuous (cosRep b) :=
  continuous_tsum (cosTermC b) hb (cosBound _)
lemma cosRep_sum (hb : Summable (fun n => |b n|)) (x : ℝ) :
    HasSum (fun n => b n*co n x) (cosRep b x) :=
  (Summable.of_norm_bounded hb (fun n => cosBound b n x)).hasSum

lemma repPair (hb : Summable (fun n => |b n|)) (hf : Integrable f hemi) :
    HasSum (fun n => b n * H f n) (∫ x, cosRep b x * f x ∂hemi) := by
  have hi := int_series (cosTermC b) hb (cosBound _) (cosRep_sum hb) hf
  apply hi.congr_fun
  intro n;unfold H cosTerm
  simp_rw [mul_assoc,mul_comm (co _ _) (f _),integral_const_mul]

lemma repMean (hb : Summable (fun n => |b n|)) :
    (∫ x, cosRep b x ∂hemi) = 0 := by
  have hh := repPair hb (integrable_const (μ:=hemi) (1:ℝ))
  simp only [H,one_mul,int_hc,mul_zero,mul_one] at hh
  exact hh.unique (hasSum_zero)

lemma repH (hb : Summable (fun n => |b n|)) (n) :
    H (cosRep b) n = π/2*b n := by
  have hh := repPair hb (contInt (a:=0) (b:=π) (coC n))
  rw [H,←hh.tsum_eq]
  simp [H,int_hcc,mul_ite,mul_comm]

lemma Smooth1.summable (h : Smooth1 v v') : Summable (fun n => |H v n|) := by
  have ht : Summable (fun n => (fr n * H v n)^2) := by
    refine summable_of_sum_le (c := π*(∫ x, v' x^2 ∂hemi)/2) (fun _ => sq_nonneg _) ?_
    intro s;linarith only [h.bessel s]
  refine (sum_abs_div ht).congr ?_
  intro n;rw [abs_mul,abs_of_pos (fr_pos n),mul_div_cancel_left₀ _ (fr_pos n).ne']

lemma Smooth1.expand (h : Smooth1 v v') (x : ℝ) (hx : x ∈ Icc 0 π) :
    π*v x = avgH v + 2*cosRep (H v) x := by
  let u := fun x => π*v x - avgH v - 2*cosRep (H v) x
  have hu : Continuous u := ((continuous_const.mul h.cont).sub continuous_const).sub
    (continuous_const.mul (cosRepC h.summable))
  have hm : (∫ x, u x ∂hemi) = 0 := by
    unfold u
    rw [integral_sub (((contInt h.cont).const_mul _).sub' (integrable_const _))
        ((contInt (cosRepC h.summable)).const_mul _),
      integral_sub ((contInt h.cont).const_mul _) (integrable_const _),
      integral_const_mul,integral_const_mul,repMean h.summable,segOne pi_pos.le,avgH];ring
  have hh (n) : H u n = 0 := by
    unfold H u
    simp_rw [sub_mul,mul_assoc]
    rw [integral_sub (((intPair (contLp h.cont) (contLp (coC n))).const_mul _).sub'
        ((contInt (coC n)).const_mul _))
        ((intPair (contLp (cosRepC h.summable)) (contLp (coC n))).const_mul _),
      integral_sub ((intPair (contLp h.cont) (contLp (coC n))).const_mul _)
        ((contInt (coC n)).const_mul _),integral_const_mul,integral_const_mul,integral_const_mul,
      int_hc,← H,← H,repH h.summable];ring
  have hz := cos_complete hu hm hh x hx
  dsimp [u] at hz;linarith only [hz]


lemma Smooth1.pair (h : Smooth1 v v') (hf : MemLp f 2 hemi) (h₀ : avgH f=0) :
    HasSum (fun n => 2*(H v n * H f n)) (π*(∫ x, v x*f x ∂hemi)) := by
  have he : π * (∫ x, v x*f x ∂hemi) = 2*(∫ x, cosRep (H v) x * f x ∂hemi) := by
    rw [←integral_const_mul]
    have hh : (fun x => π*(v x*f x)) =ᵐ[hemi] fun x =>
        avgH v*f x + 2*(cosRep (H v) x*f x) := by
      filter_upwards [in_seg] with x hx
      rw [←mul_assoc,h.expand x (Ioo_subset_Icc_self hx)];ring
    rw [integral_congr_ae hh,integral_add ((int_two hf).const_mul _)
      ((intPair (contLp (cosRepC h.summable)) hf).const_mul _),
      integral_const_mul,integral_const_mul,←avgH,h₀];ring
  rw [he];exact (repPair h.summable (int_two hf)).mul_left 2

end
end SN

/-! ## Resolvents and local endpoint values -/

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann


def den (s t : ℝ) (n : ℕ) := (fr n/s)^2 + t^2
def resol (a : ℕ → ℝ) (s t : ℝ) := ∑' n, a n / den s t n
def shell (f : ℝ → ℝ) (n : ℕ) := H f n ^ 2
def spectral (f : ℝ → ℝ) (s t : ℝ) := 2 * resol (shell f) s t
def globalR (f : ℝ → ℝ) (t : ℝ) := resol (pw f) 1 t
def wcoef (f : ℝ → ℝ) (s t : ℝ) (n : ℕ) := H f n / den s t n
def wall (f : ℝ → ℝ) (s t x : ℝ) := 2 * cosRep (wcoef f s t) x

variable {s t : ℝ} {a : ℕ → ℝ} {f : ℝ → ℝ}

lemma den_pos (hs : 0 < s) (t n) : 0 < den s t n := by
  have := fr_pos n;unfold den;positivity

lemma den_lb (hs : 0 < s) (t n) :
    1 / den s t n ≤ s^2 * (1/(fr n)^2) := by
  have := fr_pos n
  calc
    _ ≤ 1 / (fr n/s)^2 := one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_right (sq_nonneg _))
    _ = _ := by field_simp

lemma fr_sq (n) : 1 ≤ fr n ^ 2 := by nlinarith [fr_one n]

lemma resol_bound (hs : 0 < s) (a t : ℝ) (n : ℕ) :
    ‖a / den s t n‖ ≤ |a| * s^2 := by
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (den_pos hs t n),div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left ((den_lb hs t n).trans (mul_le_of_le_one_right
    (sq_nonneg _) (one_div_le_one_div_of_le one_pos (fr_sq n) |>.trans (by norm_num)))) (abs_nonneg _)

lemma resol_sum (hs : 0 < s) (ha : Summable a) (t : ℝ) :
    HasSum (fun n => a n / den s t n) (resol a s t) :=
  (Summable.of_norm_bounded (ha.abs.mul_right (s^2)) (fun n => resol_bound hs (a n) t n)).hasSum

lemma resol_cont (hs : 0 < s) (ha : Summable a) : Continuous (resol a s) := by
  apply continuous_tsum _ (ha.abs.mul_right (s^2)) (fun n t => resol_bound hs (a n) t n)
  intro n;exact continuous_const.div (by unfold den;fun_prop) (fun t => (den_pos hs t n).ne')

lemma wcoef_sum (hs : 0 < s) (hf : MemLp f 2 hemi) (t) :
    Summable (fun n => |wcoef f s t n|) := by
  refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) ?_
    ((sum_abs_div (sum_H hf)).mul_right (s^2))
  intro n
  rw [wcoef,abs_div,abs_of_pos (den_pos hs t n),div_eq_mul_one_div,div_eq_mul_one_div _ (fr n),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have ht : fr n ≤ fr n ^ 2 := by nlinarith [fr_one n]
  rw [mul_comm _ (s^2)]
  exact (den_lb hs t n).trans (mul_le_mul_of_nonneg_left
    (one_div_le_one_div_of_le (fr_pos n) ht) (sq_nonneg _))

lemma wall_sum (hs : 0 < s) (hf : MemLp f 2 hemi) (t x) :
    HasSum (fun n => 2*(wcoef f s t n * co n x)) (wall f s t x) :=
  (cosRep_sum (wcoef_sum hs hf t) x).mul_left 2

end
end SN

/-! ## Point evaluation controlled by the gap in the variational bound -/

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann


variable {s t : ℝ} {v v' f : ℝ → ℝ}

def work (s t : ℝ) (v v' : ℝ → ℝ) :=
  π*((∫ x, v' x ^ 2 ∂hemi)/s^2 + t^2*(∫ x, v x ^ 2 ∂hemi))
def penalty (s t : ℝ) := 1/t^2 + 2 * s^2 * (∑' n, 1 / fr n^2)
def gap (f : ℝ → ℝ) (s t : ℝ) (v v' : ℝ → ℝ) :=
  spectral f s t + work s t v v' - 2 * (π*(∫ x, v x*f x ∂hemi))

lemma penalty_pos (s : ℝ) (ht : 0 < t) : 0 < penalty s t := by
  have h : 0 ≤ ∑' n, 1 / fr n^2 := tsum_nonneg (fun _ => by positivity)
  unfold penalty;positivity

lemma Smooth1.work (h : Smooth1 v v') (s t : ℝ) (S : Finset ℕ) :
    t^2*avgH v^2 + ∑ n ∈ S, 2*den s t n*H v n^2 ≤ SN.work s t v v' := by
  have h₁ := div_le_div_of_nonneg_right (h.bessel S) (sq_nonneg s)
  have h₂ := mul_le_mul_of_nonneg_left (mean_bessel (contLp h.cont) S) (sq_nonneg t)
  have he :
      (∑ n ∈ S, 2*den s t n*H v n^2) =
      (2 * (∑ n ∈ S, (fr n * H v n)^2))/s^2 + t^2*(2*(∑ n ∈ S, H v n^2)) := by
    simp only [Finset.mul_sum,Finset.sum_div,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _;unfold den;ring
  rw [he,SN.work]
  simp only [div_eq_mul_inv] at h₁ ⊢
  linarith only [h₁,h₂]

lemma one_cost {D : ℝ} (hD : 0 < D) {y : ℝ} (hy : |y| ≤ 1) {r : ℝ} (hr : 1/D ≤ r)
    (u g b : ℝ) :
    2*b*(2*(u*y) - 2*(g/D*y)) + 2*(2*(u*g)) ≤
    2*(g^2/D) + 2*D*u^2 + 2*b^2*r := by
  have hh := mul_le_mul_of_nonneg_left
    (show y^2/D ≤ r from (div_le_div_of_nonneg_right
      (show y^2 ≤ 1 by nlinarith [sq_abs y,abs_nonneg y]) hD.le).trans hr) (sq_nonneg b)
  have hi := div_nonneg (sq_nonneg (D*u - (g+b*y))) hD.le
  calc
    _ ≤ 2*(g^2/D) + 2*D*u^2 + 2*(b^2*(y^2/D)) := by
      apply sub_nonneg.mp
      have e : 2*(g^2/D) + 2*D*u^2 + 2*(b^2*(y^2/D)) -
          (2*b*(2*(u*y) - 2*(g/D*y)) + 2*(2*(u*g))) = 2*((D*u - (g+b*y))^2/D) := by field_simp;ring
      rw [e];exact mul_nonneg zero_le_two hi
    _ ≤ _ := by linarith only [hh]

lemma zero_cost (ht : 0 < t) (m b : ℝ) :
    2*b*m ≤ t^2*m^2+b^2*(1/t^2) := by
  rw [←div_eq_mul_one_div]
  field_simp
  nlinarith only [sq_nonneg (t^2*m-b)]


set_option maxHeartbeats 500000 in
lemma Smooth1.loss (h : Smooth1 v v') (hs : 0 < s) (ht : 0 < t)
    (hf : MemLp f 2 hemi) (hm : avgH f=0)
    {x : ℝ} (hx : x ∈ Icc 0 π) (b : ℝ) :
    2*b*(π*v x-wall f s t x) ≤ gap f s t v v' + b^2 * penalty s t := by
  have ha := ((((cosRep_sum h.summable x).mul_left 2).sub (wall_sum hs hf t x)).mul_left
    (2*b)).add ((h.pair hf hm).mul_left 2)
  have hb := ((resol_sum hs (sum_H hf) t).mul_left 2).add
    (fr_inv_sq.hasSum.mul_left (2*b^2*s^2))
  have hl : 2*b*avgH v +
      (2*b*(2*cosRep (H v) x-wall f s t x)+2*(π*(∫ y, v y*f y ∂hemi))) ≤
      SN.work s t v v' + b^2*(1/t^2) + (2*resol (shell f) s t +
      2*b^2*s^2*(∑' n, 1/fr n^2)) := by
    refine le_of_tendsto_of_tendsto (tendsto_const_nhds.add ha) (tendsto_const_nhds.add hb)
      (Eventually.of_forall ?_)
    intro S
    have hh := Finset.sum_le_sum (s := S) fun n _ =>
      one_cost (den_pos hs t n) (co_abs n x) (den_lb hs t n) (H v n) (H f n) b
    have hw := h.work s t S
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_sub_distrib] at hh
    simp only [wcoef,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_sub_distrib]
    linarith only [hh,hw,zero_cost ht (avgH v) b]
  rw [h.expand x hx,gap,spectral,penalty]
  linarith only [hl]

lemma Smooth1.gap_nn (h : Smooth1 v v') (hs : 0 < s) (ht : 0 < t)
    (hf : MemLp f 2 hemi) (hm : avgH f=0) : 0 ≤ gap f s t v v' := by
  simpa using h.loss hs ht hf hm (left_mem_Icc.mpr pi_pos.le) 0

lemma Smooth1.trace_gap (h : Smooth1 v v') (hs : 0 < s) (ht : 0 < t)
    (hf : MemLp f 2 hemi) (hm : avgH f=0)
    {x : ℝ} (hx : x ∈ Icc 0 π) :
    (π*v x-wall f s t x)^2 ≤ penalty s t * gap f s t v v' := by
  have he := h.loss hs ht hf hm hx ((π*v x-wall f s t x)/penalty s t)
  have hp := penalty_pos s ht
  field_simp at he
  linarith only [he]

end
end SN

/-! ## Global maximizing sequence at a fixed spectral parameter -/

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann


def loadC (f : ℝ → ℝ) (t : ℝ) (n : ℕ) := A f n / (π*den 1 t n)
def loadS (f : ℝ → ℝ) (t : ℝ) (n : ℕ) := B f n / (π*den 1 t n)
def probe (f : ℝ → ℝ) (t : ℝ) (m : ℕ) := trig (Finset.range m) (loadC f t) (loadS f t)
def slopeP (f : ℝ → ℝ) (t : ℝ) (m : ℕ) :=
  trig (Finset.range m) (vel (loadS f t)) (fun n => -vel (loadC f t) n)
def profit (f : ℝ → ℝ) (t : ℝ) (v v' : ℝ → ℝ) :=
  2 * (π*(∫ x, v x*f x ∂circ)) - π*((∫ x, v' x^2 ∂circ) + t^2*(∫ x, v x^2 ∂circ))

lemma probeC (f t m) : Smooth1 (probe f t m) (slopeP f t m) := by
  refine ⟨trigC _ _ _,trigC _ _ _,?_⟩
  intro x
  unfold probe slopeP trig
  apply HasDerivAt.fun_sum (A := fun n y => loadC f t n*co n y+loadS f t n*si n y)
  intro n _
  have h := ((der_co n x).const_mul (loadC f t n)).add ((der_si n x).const_mul (loadS f t n))
  convert h using 1
  · rfl
  unfold vel;ring

variable {f : ℝ → ℝ}

lemma probe_val (hf : MemLp f 2 circ) (t m) :
    profit f t (probe f t m) (slopeP f t m) =
      ∑ n ∈ Finset.range m, pw f n / den 1 t n := by
  rw [profit,probe,slopeP,trig_pair hf,trigSq,trigSq]
  simp only [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl;intro n _
  have hd := den_pos one_pos t n
  unfold loadC loadS vel pw
  field_simp
  simp only [den,div_one];ring

lemma probe_lim (hf : MemLp f 2 circ) (t : ℝ) :
    Tendsto (fun m => profit f t (probe f t m) (slopeP f t m)) atTop (𝓝 (globalR f t)) := by
  simp_rw [probe_val hf]
  exact (resol_sum one_pos (sum_pw hf) t).tendsto_sum_nat

end
end SN

/-! ## Coordinates on a partition -/

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann


structure Cuts (m : ℕ) where
  x : ℕ → ℝ
  mono : StrictMono x
  last : x m = x 0 + 2*π

namespace Cuts
variable {m : ℕ} (C : Cuts m) {f : ℝ → ℝ}

def sc (i : ℕ) := (C.x (i+1) - C.x i) / π
def arc (i : ℕ) := seg (C.x i) (C.x (i+1))
def chart (i : ℕ) (y : ℝ) := C.x i + C.sc i * y
def pull (i : ℕ) (f : ℝ → ℝ) (y : ℝ) := f (C.chart i y)

lemma step (i : ℕ) : C.x i < C.x (i+1) := C.mono (Nat.lt_succ_self _)
lemma pos (i : ℕ) : 0 < C.sc i := div_pos (sub_pos.mpr (C.step i)) pi_pos
lemma start (i : ℕ) : C.chart i 0 = C.x i := by simp [chart]
lemma finish (i : ℕ) : C.chart i π = C.x (i+1) := by
  rw [chart,sc,div_mul_cancel₀ _ pi_pos.ne',add_sub_cancel]

lemma chart_in (i : ℕ) {x : ℝ} (hx : x ∈ Ioo 0 π) :
    C.chart i x ∈ Ioo (C.x i) (C.x (i+1)) := by
  have hh : StrictMono (C.chart i) :=
    fun _ _ he => add_lt_add_right (mul_lt_mul_of_pos_left he (C.pos i)) _
  exact ⟨(C.start i) ▸ hh hx.1,(C.finish i) ▸ hh hx.2⟩

lemma sum_seg (hp : Per f) (hf : Integrable f circ) :
    (∑ i : Fin m, ∫ x, f x ∂C.arc i) = ∫ x, f x ∂circ := by
  let F := fun i => ∫ x in C.x 0..C.x i, f x
  have he (i : ℕ) : (∫ x, f x ∂C.arc i) = F (i+1) - F i := by
    rw [arc,segI (C.step i).le,eq_sub_iff_add_eq,add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals (per_int hp hf _ _) (per_int hp hf _ _)
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun i => F (i+1)-F i),Finset.sum_range_sub]
  simp only [F,C.last,intervalIntegral.integral_same,sub_zero,circ_shift hp]

lemma scale (i) (f) : (∫ x, f x ∂C.arc i) = C.sc i * ∫ y, C.pull i f y ∂hemi := by
  rw [arc,segI (C.step i).le,segI pi_pos.le]
  simp only [pull,chart]
  rw [intervalIntegral.integral_comp_mul_left (fun y => f (C.x i+y)) (C.pos i).ne',
    intervalIntegral.integral_comp_add_left,smul_eq_mul,mul_zero,add_zero,
    show C.x i + C.sc i*π = _ from C.finish i,mul_inv_cancel_left₀ (C.pos i).ne']

lemma sum_pull (hp : Per f) (hf : Integrable f circ) :
    (∑ i : Fin m, C.sc i * ∫ x, C.pull i f x ∂hemi) = ∫ x, f x ∂circ := by
  simp_rw [← C.scale]; exact C.sum_seg hp hf

lemma pullLp (hp : Per f) (hf : MemLp f 2 circ) (i) : MemLp (C.pull i f) 2 hemi := by
  apply scale_Lp (C.pos i) pi_pos.le (f:=fun x => f (C.x i+x))
  apply add_Lp _ (mul_le_mul_of_nonneg_left pi_pos.le (C.pos i).le)
  exact per_Lp hp hf (by rw [mul_zero,add_zero];exact le_add_of_nonneg_right (mul_nonneg (C.pos i).le pi_pos.le))

lemma pullAE {P : ℝ → Prop} (h : ∀ᵐ x ∂volume, P x) (i) :
    ∀ᵐ y ∂hemi, P (C.chart i y) :=
  ae_restrict_of_ae (ae_times (C.pos i).ne' (ae_plus _ h))

lemma pushAE {P : ℝ → Prop} {i : ℕ}
    (h : ∀ᵐ y ∂hemi, P (C.chart i y)) : ∀ᵐ x ∂C.arc i, P x := by
  have hh := (ae_restrict_iff' measurableSet_Ioc).mp h
  have hp := C.pos i
  have ha := ae_plus (-(C.x i)) (ae_times (inv_ne_zero hp.ne') hh)
  filter_upwards [in_seg,ae_restrict_of_ae ha] with x hx he
  have hm : (C.sc i)⁻¹*(-C.x i+x) ∈ Ioc 0 π := by
    rw [inv_mul_eq_div]
    refine ⟨div_pos (by linarith [hx.1]) hp,(div_le_iff₀ hp).mpr ?_⟩
    have ht := C.finish i;rw [chart] at ht;linarith [hx.2]
  have ht := he hm
  rwa [chart,mul_inv_cancel_left₀ hp.ne',add_neg_cancel_left] at ht

end Cuts

end
end SN

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann


namespace Cuts
variable {m : ℕ} (C : Cuts m) {f u v : ℝ → ℝ}

def splitR (C : Cuts m) (f : ℝ → ℝ) (t : ℝ) :=
  ∑ i : Fin m, C.sc i * spectral (C.pull i f) (C.sc i) t

def derivPull (i) (v : ℝ → ℝ) (y : ℝ) := C.sc i * C.pull i v y
def lack (f : ℝ → ℝ) (t : ℝ) (u v : ℝ → ℝ) (i : ℕ) :=
  gap (C.pull i f) (C.sc i) t (C.pull i u) (C.derivPull i v)
def balanced (f : ℝ → ℝ) : Prop := ∀ i : Fin m, avgH (C.pull i f) = 0

lemma smooth (i) (h : Smooth1 u v) : Smooth1 (C.pull i u) (C.derivPull i v) := by
  have hc : Continuous (C.chart i) := by unfold chart;fun_prop
  refine ⟨h.cont.comp hc,continuous_const.mul (h.slope.comp hc),?_⟩
  intro x
  have hd : HasDerivAt (C.chart i) (C.sc i) x := by
    have hh := ((hasDerivAt_id' x).const_mul (C.sc i)).const_add (C.x i)
    rw [mul_one] at hh;exact hh
  rw [derivPull,mul_comm];exact (h.deriv _).comp x hd

lemma work_pull (i t) (u v : ℝ → ℝ) :
    C.sc i * work (C.sc i) t (C.pull i u) (C.derivPull i v) =
    π*((∫ x, v x^2 ∂C.arc i) + t^2*(∫ x, u x^2 ∂C.arc i)) := by
  rw [work,C.scale i (fun x => v x^2),C.scale i (fun x => u x^2)]
  simp only [derivPull,pull,mul_pow,integral_const_mul]
  rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 (C.pos i).ne')];ring

lemma split_profit (t : ℝ) (hun : Per u) (hvn : Per v) (h : Smooth1 u v)
    (hp : Per f) (hf : MemLp f 2 circ) :
    (∑ i : Fin m, C.sc i * C.lack f t u v i) = C.splitR f t - profit f t u v := by
  have h₁ : (∑ i : Fin m, C.sc i * (∫ x, C.pull i u x*C.pull i f x ∂hemi)) =
      ∫ x, u x*f x ∂circ :=
    C.sum_pull (f := fun x => u x*f x) (hun.mul hp) (intPair (contLp h.cont) hf)
  have h₂ := C.sum_seg (per_sq hun) (contLp h.cont).integrable_sq
  have h₃ := C.sum_seg (per_sq hvn) (contLp h.slope).integrable_sq
  rw [splitR,profit,←h₁,←h₂,←h₃]
  simp only [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl;intro i _
  rw [lack,gap,mul_sub,mul_add,C.work_pull];ring


lemma lack_nn (hp : Per f) (hf : MemLp f 2 circ) (hb : C.balanced f) {t : ℝ} (ht : 0 < t) (h : Smooth1 u v) (i : Fin m) : 0 ≤ C.lack f t u v i :=
  (C.smooth i h).gap_nn (C.pos _) ht (C.pullLp hp hf _) (hb i)

lemma compare (hp : Per f) (hf : MemLp f 2 circ) (hb : C.balanced f) {t : ℝ} (ht : 0 < t) (hun : Per u) (hvn : Per v) (h : Smooth1 u v) :
    profit f t u v ≤ C.splitR f t := by
  rw [← sub_nonneg,← C.split_profit t hun hvn h hp hf]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (C.pos i).le (C.lack_nn hp hf hb ht h i)

lemma global_le (hp : Per f) (hf : MemLp f 2 circ) (hb : C.balanced f) {t : ℝ} (ht : 0 < t) : globalR f t ≤ C.splitR f t :=
  le_of_tendsto (probe_lim hf t) (Eventually.of_forall fun N =>
    C.compare hp hf hb ht (trigP _ _ _) (trigP _ _ _) (probeC f t N))

end Cuts

end
end SN

/-! ## Continuity across each cut under equality -/

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann


namespace Cuts
variable {m : ℕ} (C : Cuts m) {f : ℝ → ℝ}

lemma lack_lim (hp : Per f) (hf : MemLp f 2 circ) (hb : C.balanced f) {t : ℝ} (ht : 0 < t)
  (he : globalR f t = C.splitR f t) (i : Fin m) :
    Tendsto (fun N => C.lack f t (probe f t N) (slopeP f t N) i) atTop (𝓝 0) := by
  have hu : Tendsto (fun N => (C.splitR f t - profit f t (probe f t N) (slopeP f t N))/C.sc i)
      atTop (𝓝 0) := by
    have hh := ((probe_lim hf t).const_sub (C.splitR f t)).div_const (C.sc i)
    rw [he,sub_self,zero_div] at hh;exact hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun N => C.lack_nn hp hf hb ht (probeC _ _ _) i) ?_
  intro N
  rw [le_div_iff₀ (C.pos _),mul_comm,←C.split_profit (u:=probe f t N) (v:=slopeP f t N) t (trigP _ _ _)
    (trigP _ _ _) (probeC _ _ _) hp hf]
  exact Finset.single_le_sum (fun j _ => mul_nonneg (C.pos _).le
    (C.lack_nn hp hf hb ht (probeC _ _ _) j)) (Finset.mem_univ i)

lemma wall_lim (hp : Per f) (hf : MemLp f 2 circ) (hb : C.balanced f) {t : ℝ} (ht : 0 < t)
  (he : globalR f t = C.splitR f t) (i : Fin m) {y : ℝ} (hy : y ∈ Icc 0 π) :
    Tendsto (fun N => π*probe f t N (C.chart i y)) atTop
      (𝓝 (wall (C.pull i f) (C.sc i) t y)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hl := ((C.lack_lim hp hf hb ht he i).const_mul (penalty (C.sc i) t)).sqrt
  rw [mul_zero,sqrt_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun N => norm_nonneg _) ?_
  intro N
  dsimp only
  rw [Real.norm_eq_abs,←sqrt_sq_eq_abs]
  exact sqrt_le_sqrt ((C.smooth i (probeC f t N)).trace_gap (C.pos i) ht (C.pullLp hp hf i)
    (hb i) hy)

lemma glue (hp : Per f) (hf : MemLp f 2 circ) (hb : C.balanced f) {t : ℝ} (ht : 0 < t)
  (he : globalR f t = C.splitR f t) (i j : Fin m) (hij : i.val+1 = j.val) :
    wall (C.pull i f) (C.sc i) t π = wall (C.pull j f) (C.sc j) t 0 := by
  have hl := C.wall_lim hp hf hb ht he i (right_mem_Icc.mpr pi_pos.le)
  have hr := C.wall_lim hp hf hb ht he j (left_mem_Icc.mpr pi_pos.le)
  rw [C.finish,hij] at hl
  rw [C.start] at hr
  exact tendsto_nhds_unique hl hr

end Cuts

end
end SN

/-! ## Integration over the positive spectral parameter -/

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann


abbrev ray := (volume : Measure ℝ).restrict (Ioi 0)

variable {s : ℝ} {a : ℕ → ℝ}

lemma single_int (hs : 0 < s) (n : ℕ) (z : ℝ) :
    Integrable (fun t => z / den s t n) ray ∧
    (∫ t, z / den s t n ∂ray) = (π/2*s)*(z / fr n) := by
  let c := fr n/s
  have hc : 0 < c := div_pos (fr_pos _) hs
  have he (t : ℝ) : z / den s t n = (z/c^2)*(1+(c⁻¹*t)^2)⁻¹ := by
    change z/(c^2+t^2) = _
    field_simp
  simp_rw [he]
  have hi := integrable_inv_one_add_sq.integrableOn (s := Ioi (c⁻¹*0))
  constructor
  · exact ((integrableOn_Ioi_comp_mul_left_iff (fun x => (1+x^2)⁻¹) 0 (inv_pos.mpr hc)).mpr
      hi).const_mul _
  rw [integral_const_mul,ray,integral_comp_mul_left_Ioi (fun x => (1+x^2)⁻¹) _ (inv_pos.mpr hc),
    mul_zero,integral_Ioi_inv_one_add_sq,arctan_zero,sub_zero,smul_eq_mul,inv_inv]
  unfold c;have := fr_pos n;field_simp

lemma resol_int (hs : 0 < s) (ha : Summable a) (hn : ∀ n, 0 ≤ a n) :
    Integrable (resol a s) ray ∧
    (∫ t, resol a s t ∂ray) = (π/2*s)* ∑' n, a n / fr n := by
  have hi (n) := (single_int hs n (a n)).1
  have he (n) := (single_int hs n (a n)).2
  have hb (n t) : 0 ≤ a n/den s t n := div_nonneg (hn n) (den_pos hs t n).le
  have hh : Summable (fun n => a n / fr n) := .of_nonneg_of_le
    (fun n => div_nonneg (hn _) (fr_pos _).le)
    (fun n => div_le_self (hn n) (fr_one _)) ha
  constructor
  · have ht := (single_int hs 0 (∑' n, a n)).1
    refine ht.mono (resol_cont hs ha).aestronglyMeasurable (Eventually.of_forall ?_)
    intro t
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg
      (show 0 ≤ resol a s t from tsum_nonneg fun n => hb n t)]
    apply le_trans _ (le_abs_self _)
    rw [←tsum_div_const]
    apply (resol_sum hs ha t).summable.tsum_le_tsum _ (ha.div_const _)
    intro n
    apply div_le_div_of_nonneg_left (hn n) (den_pos hs _ _)
    have h₀ : fr 0 ≤ fr n := by simpa [fr] using fr_one n
    unfold den;gcongr
    all_goals first | exact div_nonneg (fr_pos _).le hs.le | assumption
  have hsum : Summable (fun n => ∫ t, ‖a n/den s t n‖ ∂ray) := by
    simp_rw [Real.norm_eq_abs,abs_of_nonneg (hb _ _),he]
    exact hh.mul_left _
  unfold resol
  rw [←integral_tsum_of_summable_integral_norm hi hsum]
  simp_rw [he,tsum_mul_left]

end
end SN

/-! ## The comparison between the circle and its pieces -/

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann


namespace Cuts
variable {m : ℕ} (C : Cuts m) {f : ℝ → ℝ}

def cost (C : Cuts m) (f : ℝ → ℝ) :=
  ∑ i : Fin m, C.sc i^2 * hQ (C.pull i f)

lemma split_int (hp : Per f) (hf : MemLp f 2 circ) :
    Integrable (C.splitR f) ray ∧ (∫ t, C.splitR f t ∂ray) = π/2*C.cost f := by
  have hh (i : Fin m) := resol_int (C.pos i) (sum_H (C.pullLp hp hf i)) (fun n => sq_nonneg _)
  have ht (i : Fin m) : Integrable (fun t => C.sc i * spectral (C.pull i f) (C.sc i) t) ray :=
    (((hh i).1).const_mul 2).const_mul _
  refine ⟨integrable_finsetSum _ (fun i _ => ht i),?_⟩
  unfold splitR cost
  rw [integral_finsetSum _ (fun i _ => ht i),Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  have H : (∫ t, resol (shell (C.pull i f)) (C.sc i) t ∂ray) =
      π/2*C.sc i * ∑' n, hqt (C.pull i f) n := (hh i).2
  simp only [spectral,integral_const_mul,H,hQ]
  ring

lemma full_int (hf : MemLp f 2 circ) :
    Integrable (globalR f) ray ∧ (∫ t, globalR f t ∂ray) = π/2*Q f := by
  have he := resol_int one_pos (sum_pw hf) (pw_nn _)
  rw [mul_one] at he;exact he

lemma split_cont (hp : Per f) (hf : MemLp f 2 circ) : Continuous (C.splitR f) := by
  apply continuous_finsetSum
  intro i _;exact continuous_const.mul (continuous_const.mul
    (resol_cont (C.pos _) (sum_H (C.pullLp hp hf _))))


lemma dom_ae (hp : Per f) (hf : MemLp f 2 circ) (hb : C.balanced f) : globalR f ≤ᵐ[ray] C.splitR f :=
  (ae_restrict_mem measurableSet_Ioi).mono fun _ ht => C.global_le hp hf hb ht

lemma domain (hp : Per f) (hf : MemLp f 2 circ) (hb : C.balanced f) : Q f ≤ C.cost f := by
  have hh := integral_mono_ae (full_int hf).1 (C.split_int hp hf).1 (C.dom_ae hp hf hb)
  rw [(full_int hf).2,(C.split_int hp hf).2] at hh
  exact le_of_mul_le_mul_left hh (by positivity)

lemma dom_eq (hp : Per f) (hf : MemLp f 2 circ) (hb : C.balanced f) (he : Q f = C.cost f) (t : ℝ) (ht : 0 < t) : globalR f t = C.splitR f t := by
  have h₁ := full_int hf
  have h₂ := C.split_int hp hf
  have h₃ := C.dom_ae hp hf hb
  have h₄ : (∫ x, C.splitR f x-globalR f x ∂ray) = 0 := by
    rw [integral_sub h₂.1 h₁.1,h₂.2,h₁.2,he,sub_self]
  have hz := (integral_eq_zero_iff_of_nonneg_ae
    (show 0 ≤ᵐ[ray] fun x => C.splitR f x-globalR f x from
      h₃.mono fun _ hx => sub_nonneg.mpr hx) (h₂.1.sub' h₁.1)).mp h₄
  have hh : globalR f =ᵐ[ray] C.splitR f := hz.mono fun _ hx => (sub_eq_zero.mp hx).symm
  exact Measure.eqOn_of_ae_eq hh (resol_cont one_pos (sum_pw hf)).continuousOn
    (C.split_cont hp hf).continuousOn (by rw [isOpen_Ioi.interior_eq];exact subset_closure)
    (show t ∈ Ioi 0 from ht)

lemma dom_glue (hp : Per f) (hf : MemLp f 2 circ) (hb : C.balanced f) (he : Q f = C.cost f) (i j : Fin m) (hij : i.val+1 = j.val) (t : ℝ) (ht : 0 < t) :
    wall (C.pull i f) (C.sc i) t π = wall (C.pull j f) (C.sc j) t 0 :=
  C.glue hp hf hb ht (C.dom_eq hp hf hb he t ht) i j hij

end Cuts

end
end SN

/-! ## Rigidity from the leading endpoint coefficient -/

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann


def ratio (s L : ℝ) (n : ℕ) := 1/(L^2*den s 0 n)
def seqTerm (f : ℝ → ℝ) (s L x : ℝ) (p : ℕ) (t : ℝ) (n : ℕ) :=
  (wcoef f s t n * co n x) * (ratio s L n)^p
def moment (f : ℝ → ℝ) (s L x : ℝ) (p : ℕ) (t : ℝ) :=
  ∑' n, seqTerm f s L x p t n

variable {s L a : ℝ} {f g : ℝ → ℝ}

lemma ratio_eq (hs : 0 < s) (hl : s ≤ L) (n) :
    ratio s L n = (s/(L*fr n))^2 := by
  have hp := hs.trans_le hl;have := fr_pos n
  rw [ratio,den];field_simp;ring

lemma ratio_range (hs : 0 < s) (hl : s ≤ L) (n) :
    0 ≤ ratio s L n ∧ ratio s L n ≤ 1 := by
  rw [ratio_eq hs hl];refine ⟨sq_nonneg _,?_⟩
  have hp := hs.trans_le hl;have := fr_pos n
  exact pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr
    (hl.trans (le_mul_of_one_le_right hp.le (fr_one _))))

lemma ratio_lt (hs : 0 < s) (hl : s ≤ L) {n : ℕ} (h : ¬ (s=L ∧ n=0)) :
    ratio s L n < 1 := by
  rw [ratio_eq hs hl]
  have hp := hs.trans_le hl;have := fr_pos n
  apply pow_lt_one₀ (by positivity) _ (by decide)
  rw [div_lt_one (by positivity)]
  by_cases he : s=L
  · have hn : 0 < n := Nat.pos_of_ne_zero fun h' => h ⟨he,h'⟩
    have ht : 1 < fr n := by unfold fr;exact_mod_cast (show 1 < n+1 by omega)
    rw [he];exact lt_mul_of_one_lt_right hp ht
  exact (hl.lt_of_ne he).trans_le (le_mul_of_one_le_right hp.le (fr_one _))

lemma seq_bound (hs : 0 < s) (hl : s ≤ L) (f : ℝ → ℝ) (x p t n) :
    ‖seqTerm f s L x p t n‖ ≤ |wcoef f s 0 n| := by
  obtain ⟨h₁,h₂⟩ := ratio_range hs hl n
  rw [seqTerm,Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg h₁ _)]
  apply (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ h₁ h₂)).trans
  rw [abs_mul]
  apply (mul_le_of_le_one_right (abs_nonneg _) (co_abs _ _)).trans
  rw [wcoef,wcoef,abs_div,abs_div,abs_of_pos (den_pos hs _ _),abs_of_pos (den_pos hs _ _)]
  apply div_le_div_of_nonneg_left (abs_nonneg _) (den_pos hs _ _)
  simp [den,sq_nonneg]

lemma moment_sum (hs : 0 < s) (hl : s ≤ L) (hf : MemLp f 2 hemi) (x p t) :
    HasSum (seqTerm f s L x p t) (moment f s L x p t) :=
  (Summable.of_norm_bounded (wcoef_sum hs hf 0) (seq_bound hs hl f x p t)).hasSum

lemma moment_cont (hs : 0 < s) (hl : s ≤ L) (hf : MemLp f 2 hemi) (x p) :
    Continuous (moment f s L x p) := by
  apply continuous_tsum (f:=fun n t => seqTerm f s L x p t n) _
    (wcoef_sum hs hf 0) (fun n t => seq_bound hs hl f x p t n)
  intro n
  unfold seqTerm wcoef
  exact ((continuous_const.div (by unfold den;fun_prop)
    (fun t => (den_pos hs t n).ne')).mul continuous_const).mul continuous_const


lemma moment_step (hs : 0 < s) (hl : s ≤ L) (hf : MemLp f 2 hemi) (x p t) :
    moment f s L x p 0 - moment f s L x p t =
    (t^2*L^2)*moment f s L x (p+1) t := by
  have hh := (moment_sum hs hl hf x p 0).sub (moment_sum hs hl hf x p t)
  refine hh.unique (((moment_sum hs hl hf x (p+1) t).mul_left _).congr_fun ?_)
  intro n
  rw [seqTerm,seqTerm,seqTerm,wcoef,wcoef]
  have hu : den s t n = den s 0 n + t^2 := by simp [den]
  have h₀ := den_pos hs 0 n
  have ht := den_pos hs t n
  have hp := hs.trans_le hl
  change _ = (t^2*L^2) * (wcoef f s t n * co n x * ratio s L n ^ (p+1))
  rw [wcoef,pow_succ _ p]
  generalize ratio s L n ^ p = z
  rw [ratio]
  field_simp
  rw [hu];ring

lemma moment_match (hs : 0 < s) (ha : 0 < a) (hl : s ≤ L) (hb : a ≤ L)
    (hf : MemLp f 2 hemi) (hg : MemLp g 2 hemi)
    {x y : ℝ} (he : ∀ t, 0 < t → wall f s t x = wall g a t y)
    (p : ℕ) : ∀ t, 0 ≤ t → moment f s L x p t = moment g a L y p t := by
  induction p with
  | zero =>
    have hh (t) (ht : 0 < t) : moment f s L x 0 t = moment g a L y 0 t := by
      have hi := mul_left_cancel₀ two_ne_zero (he t ht)
      simpa only [moment,seqTerm,pow_zero,mul_one,cosRep,cosTerm] using hi
    have hm : EqOn (moment f s L x 0) (moment g a L y 0) (Ioi 0) := fun _ => hh _
    have hu := hm.closure (moment_cont hs hl hf _ _) (moment_cont ha hb hg _ _)
    rw [closure_Ioi] at hu;exact fun _ hh' => hu hh'
  | succ p ih =>
    have hh (t) (ht : 0 < t) : moment f s L x (p+1) t = moment g a L y (p+1) t := by
      have hp := hs.trans_le hl
      apply mul_left_cancel₀ (show t^2*L^2 ≠ 0 by positivity)
      rw [←moment_step hs hl hf,←moment_step ha hb hg,ih 0 le_rfl,ih t ht.le]
    have hm : EqOn (moment f s L x (p+1)) (moment g a L y (p+1)) (Ioi 0) := fun _ => hh _
    have hu := hm.closure (moment_cont hs hl hf _ _) (moment_cont ha hb hg _ _)
    rw [closure_Ioi] at hu;exact fun _ hh' => hu hh'


def leadTerm (f : ℝ → ℝ) (s L x : ℝ) := if s=L then wcoef f s 0 0 * co 0 x else 0

lemma lead_lim (hs : 0 < s) (hl : s ≤ L) (hf : MemLp f 2 hemi) (x) :
    Tendsto (fun p => moment f s L x p 0) atTop (𝓝 (leadTerm f s L x)) := by
  let g := fun n : ℕ => if n=0 then leadTerm f s L x else 0
  have hh : (∑' n, g n) = leadTerm f s L x := (hasSum_ite_eq 0 (leadTerm f s L x)).tsum_eq
  rw [←hh]
  refine tendsto_tsum_of_dominated_convergence (f := fun p n => seqTerm f s L x p 0 n)
    (wcoef_sum hs hf 0) ?_ (Eventually.of_forall (fun _ => seq_bound hs hl f x _ 0))
  intro n
  by_cases he : s=L ∧ n=0
  · rcases he with ⟨rfl,rfl⟩
    have hr : ratio s s 0 = 1 := by rw [ratio_eq hs le_rfl];simp [fr,hs.ne']
    simp only [seqTerm,hr,one_pow,mul_one,g,if_pos,leadTerm]
    exact tendsto_const_nhds
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (ratio_range hs hl n).1 (ratio_lt hs hl he)).const_mul (wcoef f s 0 n * co n x)
  rw [mul_zero] at ht
  have hz : g n = 0 := by
    by_cases hn : n=0
    · simp [g,leadTerm,hn,show s ≠ L from fun ha => he ⟨ha,hn⟩]
    simp [g,hn]
  rw [hz];exact ht

lemma lead_match (hs : 0 < s) (ha : 0 < a) (hl : s ≤ L) (hb : a ≤ L)
    (hf : MemLp f 2 hemi) (hg : MemLp g 2 hemi)
    {x y : ℝ} (he : ∀ t, 0 < t → wall f s t x = wall g a t y) :
    leadTerm f s L x = leadTerm g a L y := by
  have ht := lead_lim hs hl hf x
  simp_rw [fun p => moment_match hs ha hl hb hf hg he p 0 le_rfl] at ht
  exact tendsto_nhds_unique ht (lead_lim ha hb hg y)

lemma lead_ne (hs : 0 < s) (hf : H f 0 ≠ 0) {x : ℝ} (hx : co 0 x ≠ 0) :
    leadTerm f s s x ≠ 0 := by
  rw [leadTerm,if_pos rfl,wcoef]
  exact mul_ne_zero (div_ne_zero hf (den_pos hs _ _).ne') hx


lemma lead_transfer (hs : 0 < s) (ha : 0 < a)
    (hf : MemLp f 2 hemi) (hg : MemLp g 2 hemi)
    {x y : ℝ} (hx : co 0 x ≠ 0) (hy : co 0 y ≠ 0)
    (he : ∀ t, 0 < t → wall f s t x = wall g a t y)
    (hn : H f 0 ≠ 0) (hz : H g 0 = 0 → ∀ n, H g n = 0) :
    s = a ∧ H g 0 ≠ 0 := by
  have hp := lead_ne hs hn hx
  have hn' : H g 0 ≠ 0 := by
    intro hh
    have hu (t : ℝ) : wall g a t y = 0 := by
      simp [wall,cosRep,cosTerm,wcoef,hz hh]
    have hw (t : ℝ) (ht : 0 < t) : wall f s t x = wall g s t y := by
      rw [he t ht,hu];simp [wall,cosRep,cosTerm,wcoef,hz hh]
    apply hp
    rw [lead_match hs hs le_rfl le_rfl hf hg hw]
    simp [leadTerm,wcoef,hh]
  refine ⟨?_,hn'⟩
  rcases lt_trichotomy s a with h|h|h
  · exfalso
    apply lead_ne ha hn' hy
    rw [← lead_match hs ha h.le le_rfl hf hg he, leadTerm,if_neg h.ne]
  · exact h
  exfalso
  apply hp
  rw [lead_match hs ha le_rfl h.le hf hg he,leadTerm,if_neg h.ne]

end
end SN

/-! ## Combining the local bounds -/

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann


variable {m r : ℕ} {C : Cuts m} {w f : ℝ → ℝ} {W c d α : ℝ}

structure Eligible (C : Cuts m) (w f : ℝ → ℝ) : Prop where
  per : Per f
  lp : MemLp f 2 circ
  bound : (∫ x, f x^2 ∂circ) ≤ 1
  supp : ∀ᵐ x ∂circ, f x=0 ∨ w x=1
  bal : C.balanced f

def EvenCost (C : Cuts m) (w : ℝ → ℝ) (c d W : ℝ) : Prop :=
  ∀ i : Fin m, c*C.sc i + 2*d*(∫ x, w x ∂C.arc i) = W

structure FitCut (C : Cuts m) (w f : ℝ → ℝ) (α c d W : ℝ) extends Eligible C w f : Prop where
  wt : Per w
  box : Box w
  wt_eq : EvenCost C w c d W
  tangent : Tangent α c d
  pos : 0 < W

lemma Eligible.mean (h : Eligible C w f) : (∫ x, f x ∂circ) = 0 := by
  rw [←C.sum_pull h.per (int_two h.lp)]
  exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (h.bal i)

lemma FitCut.localData (h : FitCut C w f α c d W) (i : Fin m) :
    LocalData (C.pull i w) (C.pull i f) := by
  have he : ∀ᵐ x ∂volume, w x ∈ Icc 0 1 ∧ (f x=0 ∨ w x=1) := by
    refine ae_per ?_ ?_
    · intro x;dsimp only;rw [h.wt,h.per]
    filter_upwards [h.box.lo,h.box.hi,h.supp] with x hx hy hz
    exact ⟨⟨hx,hy⟩,hz⟩
  have hh := C.pullAE he i
  exact ⟨C.pullLp h.per h.lp _,C.pullLp h.wt h.box.lp _,hh.mono fun _ hx => hx.1,
    h.bal i,hh.mono fun _ hx => hx.2⟩

lemma FitCut.wt_pull (h : FitCut C w f α c d W) (i : Fin m) :
    C.sc i*(c+2*d*(∫ x, C.pull i w x ∂hemi)) = W := by
  have he := h.wt_eq i;rw [C.scale] at he
  rw [←he];ring

lemma FitCut.piece_estimate (h : FitCut C w f α c d W) (i : Fin m) :
    C.sc i^2 * hQ (C.pull i f) ≤ W * (∫ x, f x^2 ∂C.arc i) := by
  have hi := local_bound h.tangent.best (h.localData i)
  rw [←h.wt_pull i,C.scale]
  apply (mul_le_mul_of_nonneg_left hi (sq_nonneg (C.sc i))).trans_eq
  simp only [Cuts.pull];ring

lemma FitCut.all (h : FitCut C w f α c d W) :
    C.cost f ≤ W * (∫ x, f x^2 ∂circ) := by
  rw [← C.sum_seg (per_sq h.per) h.lp.integrable_sq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => h.piece_estimate i

lemma FitCut.le (h : FitCut C w f α c d W) : Q f ≤ W :=
  (C.domain h.per h.lp h.bal).trans (h.all.trans (mul_le_of_le_one_right h.pos.le h.bound))

lemma FitCut.sharp (h : FitCut C w f α c d W) (he : W ≤ Q f) :
    Q f = C.cost f ∧ C.cost f = W * (∫ x, f x^2 ∂circ) ∧ (∫ x, f x^2 ∂circ) = 1 := by
  have hu := C.domain h.per h.lp h.bal
  have hv := h.all
  have hn := mul_le_of_le_one_right h.pos.le h.bound
  exact ⟨le_antisymm hu (hv.trans (hn.trans he)),le_antisymm hv (hn.trans (he.trans hu)),
    le_antisymm h.bound (le_of_mul_le_mul_left (by rw [mul_one];exact he.trans (hu.trans hv)) h.pos)⟩

end
end SN

/-! ## Propagation across the partition -/

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann


variable {m : ℕ} {C : Cuts m} {w f : ℝ → ℝ} {W c d α : ℝ}

lemma sharp_piece (h : FitCut C w f α c d W) (he : W ≤ Q f) (i : Fin m) :
    hQ (C.pull i f) = (c+2*d*(∫ x, C.pull i w x ∂hemi))*(∫ x, C.pull i f x ^ 2 ∂hemi) := by
  have hh := (h.sharp he).2.1
  rw [Cuts.cost,← C.sum_seg (per_sq h.per) h.lp.integrable_sq, Finset.mul_sum] at hh
  have ho := (Finset.sum_eq_sum_iff_of_le (s:=Finset.univ) (fun j _ => h.piece_estimate j)).mp hh i
    (Finset.mem_univ _)
  rw [←h.wt_pull i,C.scale] at ho
  apply mul_left_cancel₀ (pow_ne_zero 2 (C.pos i).ne')
  rw [ho];simp only [Cuts.pull];ring

lemma active_piece (h : FitCut C w f α c d W) (he : W ≤ Q f) (i : Fin m) (hn : 0 < ∫ x, C.pull i f x ^ 2 ∂hemi) :
    H (C.pull i f) 0 ≠ 0 ∧ C.pull i w =ᵐ[hemi] cap α :=
  local_rigid h.tangent (h.localData i) hn (sharp_piece h he i)

lemma no_coeff {g : ℝ → ℝ} (hg : MemLp g 2 hemi) (hn : ¬ 0 < ∫ x, g x ^ 2 ∂hemi) :
    ∀ n, H g n = 0 := by
  have hz : (∫ x, g x ^ 2 ∂hemi) = 0 :=
    le_antisymm (not_lt.mp hn) (integral_nonneg fun _ => sq_nonneg _)
  have hh := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hg.integrable_sq).mp hz
  intro n;apply integral_eq_zero_of_ae
  filter_upwards [hh] with x hx
  exact mul_eq_zero_of_left (sq_eq_zero_iff.mp hx) _

lemma vanish_piece (h : FitCut C w f α c d W) (he : W ≤ Q f) (i : Fin m) (hz : H (C.pull i f) 0 = 0) : ∀ n, H (C.pull i f) n = 0 :=
  no_coeff (h.localData i).lp fun hn => (active_piece h he i hn).1 hz

def mark (C : Cuts m) (f : ℝ → ℝ) (i : ℕ) :=
  if H (C.pull i f) 0 = 0 then 0 else C.sc i

lemma step_mark (h : FitCut C w f α c d W) (he : W ≤ Q f) (i j : Fin m) (hij : i.val+1=j.val) : mark C f i = mark C f j := by
  have hh := C.dom_glue h.per h.lp h.bal (h.sharp he).1 i j hij
  have hi := (h.localData i).lp
  have hj := (h.localData j).lp
  have hp : co 0 π ≠ 0 := by rw [co_pi];norm_num
  have hz : co 0 0 ≠ 0 := by simp [co_zero]
  by_cases ha : H (C.pull i f) 0 = 0
  · by_cases hb : H (C.pull j f) 0 = 0
    · simp [mark,ha,hb]
    exact False.elim ((lead_transfer (C.pos j) (C.pos i) hj hi hz hp
      (fun t ht => (hh t ht).symm) hb (vanish_piece h he i)).2 ha)
  obtain ⟨hw,hb⟩ := lead_transfer (C.pos i) (C.pos j) hi hj hp hz hh ha (vanish_piece h he j)
  rw [mark,mark,if_neg ha,if_neg hb,hw]

lemma all_mark (h : FitCut C w f α c d W) (he : W ≤ Q f) (i : ℕ) (hi : i < m) : mark C f i = mark C f 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    exact (step_mark h he ⟨i,by omega⟩ ⟨i+1,hi⟩ rfl).symm.trans (ih (by omega))

lemma pos_mark (h : FitCut C w f α c d W) (he : W ≤ Q f) : 0 < mark C f 0 := by
  have hh := (h.sharp he).2.2
  rw [←C.sum_pull (per_sq h.per) h.lp.integrable_sq] at hh
  by_contra! hz
  have h₀ : (∑ i : Fin m, C.sc i * ∫ x, C.pull i (fun x => f x ^ 2) x ∂hemi) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    apply mul_nonpos_of_nonneg_of_nonpos (C.pos _).le
    apply le_of_not_gt;intro hi
    have ht := (active_piece h he i hi).1
    have hp : 0 < mark C f i := by rw [mark,if_neg ht];exact C.pos _
    rw [all_mark h he i i.isLt] at hp
    exact hz.not_gt hp
  linarith only [hh,h₀]

lemma equal_pieces (h : FitCut C w f α c d W) (he : W ≤ Q f) (i : Fin m) : C.sc i = mark C f 0 ∧ C.pull i w =ᵐ[hemi] cap α := by
  have hh := all_mark h he i i.isLt
  rw [mark] at hh
  split at hh
  · exact False.elim ((pos_mark h he).ne hh)
  rename_i hn
  have ht := (h.localData i).lp
  exact ⟨hh,(active_piece h he i (by
    by_contra hh'
    exact hn (no_coeff ht hh' 0))).2⟩

end
end SN

/-! ## Recovery of the arcs up to rotation and sets of measure zero -/

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann


variable {m r : ℕ} {C : Cuts m} {w f : ℝ → ℝ} {W c d α : ℝ}

lemma Cuts.cover (C : Cuts m) {x : ℝ} (hx : x ∈ Ioc (C.x 0) (C.x m)) :
    ∃ i : Fin m, x ∈ Ioc (C.x i) (C.x (i.val+1)) := by
  have hh (j : ℕ) (hj : j ≤ m) (hh' : x ≤ C.x j) :
      ∃ i : Fin m, x ∈ Ioc (C.x i) (C.x (i.val+1)) := by
    induction j with
    | zero => exact False.elim (hx.1.not_ge hh')
    | succ j ih =>
      rcases le_or_gt x (C.x j) with h|h
      · exact ih (by omega) h
      exact ⟨⟨j,hj⟩,h,hh'⟩
  exact hh m le_rfl hx.2

lemma Cuts.on_circle (C : Cuts m) {P : ℝ → Prop} (hp : Function.Periodic P (2*π))
    (h : ∀ i : Fin m, ∀ᵐ x ∂C.arc i, P x) : ∀ᵐ x ∂volume, P x := by
  have hh (i : Fin m) := (ae_restrict_iff' measurableSet_Ioc).mp (h i)
  have hg := ae_all_iff.mpr hh
  have hn (n : ℤ) : ∀ᵐ x ∂volume, ∀ i : Fin m,
      x - n • (2*π) ∈ Ioc (C.x i) (C.x (i.val+1)) → P (x - n • (2*π)) := by
    simp only [sub_eq_add_neg]
    exact (measurePreserving_add_right volume (-(n • (2*π)))).quasiMeasurePreserving.ae hg
  filter_upwards [ae_all_iff.mpr hn] with x hx
  obtain ⟨n,hn',_⟩ := existsUnique_sub_zsmul_mem_Ioc tau x (C.x 0)
  rw [← C.last] at hn'
  obtain ⟨i,hi⟩ := C.cover hn'
  rw [← (hp.zsmul n).sub_eq];exact hx n i hi


lemma equal_cuts (h : FitCut C w f α c d W) (he : W ≤ Q f) (i : ℕ) (hi : i ≤ m) :
    C.x i = C.x 0 + i * (mark C f 0 * π) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hs : C.sc i = mark C f 0 := (equal_pieces h he ⟨i,hi⟩).1
    rw [Cuts.sc,div_eq_iff pi_pos.ne'] at hs
    rw [Nat.cast_succ]
    linarith only [hs,ih (by omega)]

lemma mark_size (h : FitCut C w f α c d W) (he : W ≤ Q f) (hm : m = 2*r) : (r:ℝ)*mark C f 0 = 1 := by
  have hh := equal_cuts h he m le_rfl
  rw [C.last,show (m:ℝ) = 2*(r:ℝ) by exact_mod_cast hm] at hh
  apply mul_right_cancel₀ pi_pos.ne';linarith only [hh]

lemma teeth_eq (h : FitCut C w f α c d W) (he : W ≤ Q f) (hr : 0 < r) (hm : m = 2*r) :
    ∀ᵐ x ∂volume, w x = teeth r α (x-C.x 0) := by
  apply C.on_circle
  · intro x;dsimp only
    rw [h.wt,add_sub_right_comm,(teethFlat hr α).full]
  intro i
  apply C.pushAE
  obtain ⟨hs,hh⟩ := equal_pieces h he i
  filter_upwards [hh,in_seg] with y hy hy'
  have hz : (r:ℝ)*(C.chart i y-C.x 0) = y+i.val*π := by
    rw [Cuts.chart,hs,equal_cuts h he _ i.isLt.le]
    have hu := mark_size h he hm
    linear_combination (y + i.val*π) * hu
  rw [teeth,hz,(maskStep α).nat_mul i.val,maskH _ (Ioo_subset_Icc_self hy')]
  exact hy

end
end SN

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann


def density (Γ : Set ℝ) : ℝ → ℝ := wrap (Γ.indicator (fun _ => 1))

structure ArcSet (α : ℝ) (Γ : Set ℝ) : Prop where
  sub : Γ ⊆ Ico 0 (2*π)
  meas : MeasurableSet Γ
  vol : volume Γ = ENNReal.ofReal (2*π*α)

variable {Γ : Set ℝ} {α : ℝ}

lemma densityP (Γ) : Per (density Γ) := per_wrap _
lemma density01 (Γ x) : density Γ x = 0 ∨ density Γ x = 1 := by
  simp only [density,wrap,Function.comp_apply,indicator];split <;>simp

lemma density_eq (Γ) : density Γ =ᵐ[circ] Γ.indicator (fun _ => 1) := wrap_eq _

lemma ArcSet.box (h : ArcSet α Γ) : Box (density Γ) := by
  refine ⟨(wrap_Lp (Bd.ind h.meas).lp).aestronglyMeasurable,?_,?_⟩ <;>
    filter_upwards with x <;> rcases density01 Γ x with hx|hx <;> simp [hx]

lemma ArcSet.integral (h : ArcSet α Γ) (v : ℝ → ℝ) :
    (∫ x in Γ, v x) = ∫ x, density Γ x*v x ∂circ := by
  rw [arc_int h.sub h.meas]
  apply integral_congr_ae
  filter_upwards [density_eq Γ] with x hx
  rw [hx]; by_cases hm : x ∈ Γ <;> simp [hm]

lemma ArcSet.mass (h : ArcSet α Γ) (ha : 0 < α) : SN.mass (density Γ) = 2*π*α := by
  have hh := h.integral (fun _ => 1)
  simp only [setIntegral_const,Measure.real,h.vol,ENNReal.toReal_ofReal
    (mul_pos tau ha).le,smul_eq_mul,mul_one] at hh
  exact hh.symm

lemma ArcSet.bdry (h : ArcSet α Γ) (p : TrigPoly) :
    bdryL2 Γ p = ∫ x, (density Γ x*trigEval p x)^2 ∂circ := by
  rw [bdryL2,h.integral]
  apply integral_congr_ae
  filter_upwards with x
  rcases density01 Γ x with hx|hx <;> simp [hx]

lemma ArcSet.rigid {m r : ℕ} {C : Cuts m} {f : ℝ → ℝ} {W c d : ℝ}
    (hΓ : ArcSet α Γ) (hr : 0 < r) (hm : m = 2*r)
    (h : FitCut C (density Γ) f α c d W) (he : W ≤ Q f) :
    Γ =ᵐ[volume] rotSet (C.x 0) (symArcs α m) := by
  have hw := (ae_restrict_iff' measurableSet_Ioc).mp (density_eq Γ)
  filter_upwards [teeth_eq h he hr hm,hw,off_atom 0] with x hx hw' hn
  apply propext
  change x ∈ Γ ↔ x ∈ rotSet (C.x 0) (symArcs α m)
  by_cases hi : x ∈ Ico 0 (2*π)
  · rw [mem_rot hr hm hi]
    have ha := hw' ⟨lt_of_le_of_ne hi.1 hn.symm,hi.2.le⟩
    rw [←indicator_eq_one_iff_mem ℝ (s:=Γ),←indicator_eq_one_iff_mem ℝ (s:=comb α)]
    exact iff_of_eq (congrArg (· = (1:ℝ)) (ha.symm.trans hx))
  exact iff_of_false (fun hh => hi (hΓ.sub hh)) (fun hh => hi hh.1)

end
end SN

/-! ## Equally weighted moving cuts -/

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann


variable {Γ : Set ℝ} {α c d : ℝ}
def cum (Γ : Set ℝ) (c d x : ℝ) :=
  c*x/π + 2*d*(∫ y in (0:ℝ)..x, density Γ y)

lemma cum_zero (Γ c d) : cum Γ c d 0 = 0 := by simp [cum]

lemma ArcSet.cum_diff (h : ArcSet α Γ) (c d x y) :
    cum Γ c d y - cum Γ c d x = c*((y-x)/π) +
    2*d*(∫ z in x..y, density Γ z) := by
  have hi := per_int (densityP Γ) h.box.int
  have he := intervalIntegral.integral_add_adjacent_intervals (hi 0 x) (hi x y)
  unfold cum;rw [←he];ring

lemma ArcSet.cum_bound (h : ArcSet α Γ) (hd : 0 < d) (c) {x y : ℝ} (hxy : x ≤ y) :
    c*((y-x)/π) ≤ cum Γ c d y - cum Γ c d x := by
  rw [h.cum_diff]
  apply le_add_of_nonneg_right
  exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hxy (fun z _ => by
    rcases density01 Γ z with hz|hz <;>simp [hz]))

lemma ArcSet.cum_iso (h : ArcSet α Γ) (hc : 0 < c) (hd : 0 < d) :
    ∃ e : ℝ ≃o ℝ, ∀ x, e x = cum Γ c d x := by
  have hM : StrictMono (cum Γ c d) := by
    intro x y hxy
    exact sub_pos.mp ((mul_pos hc (div_pos (sub_pos.mpr hxy) pi_pos)).trans_le
      (h.cum_bound hd c hxy.le))
  have hC : Continuous (cum Γ c d) := by
    unfold cum
    exact ((continuous_const.mul continuous_id).div_const _).add
      (continuous_const.mul (intervalIntegral.continuous_primitive (per_int (densityP _) h.box.int) 0))
  have hs : Function.Surjective (cum Γ c d) := by
    intro x
    let b := |x| *π/c
    have hb : 0 ≤ b := by unfold b;positivity
    have h₁ := h.cum_bound hd c hb
    have h₂ := h.cum_bound hd c (neg_nonpos.mpr hb)
    rw [cum_zero,sub_zero,sub_zero] at h₁
    rw [cum_zero,zero_sub,neg_neg] at h₂
    have he : c * (b / π) = |x| := by unfold b;field_simp
    exact intermediate_value_univ (-b) b hC
      (show x ∈ Icc _ _ from ⟨by linarith [neg_le_abs x],by linarith [le_abs_self x]⟩)
  exact ⟨hM.orderIsoOfSurjective _ hs,fun _ => rfl⟩

lemma ArcSet.cum_shift (h : ArcSet α Γ) (ha : 0 < α) (c d x) :
    cum Γ c d (x+2*π) = cum Γ c d x + 2*(c+d*(2*π*α)) := by
  have he := h.cum_diff c d x (x+2*π)
  rw [circ_shift (densityP _),←SN.mass,h.mass ha,add_sub_cancel_left,
    mul_div_cancel_right₀ _ pi_pos.ne'] at he
  linarith only [he]

end
end SN

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann


structure Track (m : ℕ) (w : ℝ → ℝ) (c d W : ℝ) where
  cut : ℝ → Cuts m
  cont : ∀ i : ℕ, Continuous fun t => (cut t).x i
  base : (cut 0).x 0 = 0
  first : ∀ t ∈ Icc 0 W, (cut t).x 0 ∈ Icc 0 (2*π)
  shift : ∀ i : ℕ, (cut W).x i = (cut 0).x (i+1)
  even : ∀ t : ℝ, EvenCost (cut t) w c d W
  pos : 0 < W

variable {m r : ℕ} {α c d W : ℝ} {Γ : Set ℝ} {w : ℝ → ℝ}

lemma Track.bounds (P : Track m w c d W) {t : ℝ} (ht : t ∈ Icc 0 W)
    (i : ℕ) (hi : i ≤ m) : (P.cut t).x i ∈ Icc 0 (2*π+2*π) := by
  have h := P.first t ht
  refine ⟨h.1.trans ((P.cut t).mono.monotone (Nat.zero_le _)),?_⟩
  apply ((P.cut t).mono.monotone hi).trans
  rw [(P.cut t).last];exact add_le_add_left h.2 _

lemma exists_track (hΓ : ArcSet α Γ) (ha : 0 < α) (h : Tangent α c d)
    (hr : 0 < r) (hm : m = 2*r) :
    Nonempty (Track m (density Γ) c d ((c+d*(2*π*α))/r)) := by
  let L := c+d*(2*π*α)
  let W := L/r
  have hl : 0 < L := h.pos ha
  have hw : 0 < W := div_pos hl (by positivity)
  have hom : (m:ℝ)*W = 2*L := by
    rw [show (m:ℝ)=2*(r:ℝ) by exact_mod_cast hm]
    unfold W;field_simp
  obtain ⟨e,he⟩ := hΓ.cum_iso h.cp h.dp
  let X := fun (t : ℝ) (i : ℕ) => e.symm (t+i*W)
  have hx (t i) : cum Γ c d (X t i) = t+i*W := by
    rw [←he];exact e.apply_symm_apply _
  have hinj : Function.Injective (cum Γ c d) := by rw [←funext he];exact e.injective
  have hmono (t) : StrictMono (X t) := by
    intro i j hij
    exact e.symm.strictMono (add_lt_add_right (mul_lt_mul_of_pos_right (by exact_mod_cast hij) hw) _)
  have hend (t) : X t m = X t 0 + 2*π := by
    apply hinj
    rw [hx,hΓ.cum_shift ha,hx,Nat.cast_zero,zero_mul,add_zero,hom]
  let C : ℝ → Cuts m := fun t => ⟨X t,hmono t,hend t⟩
  change Nonempty (Track m (density Γ) c d W)
  refine ⟨C,?_,?_,?_,?_,?_,hw⟩
  · intro i;exact e.symm.continuous.comp (continuous_id.add continuous_const)
  · change X 0 0=0;apply hinj;rw [hx,cum_zero];simp
  · intro t ht
    have hlo : 0 ≤ e (X t 0) := by rw [he,hx,Nat.cast_zero,zero_mul,add_zero];exact ht.1
    have hwt : W ≤ (m:ℝ)*W := le_mul_of_one_le_left hw.le (by
      exact_mod_cast (show 1 ≤ m by omega))
    rw [hom] at hwt
    constructor
    · apply e.strictMono.le_iff_le.mp
      rw [he,cum_zero];exact hlo
    apply e.strictMono.le_iff_le.mp
    change e (X t 0) ≤ _
    rw [he,he,hx,Nat.cast_zero,zero_mul,add_zero,←zero_add (2*π),hΓ.cum_shift ha,cum_zero,zero_add]
    exact ht.2.trans hwt
  · intro i;change X W i = X 0 (i+1);apply hinj;rw [hx,hx,Nat.cast_add,Nat.cast_one];ring
  intro t i
  have ht := hΓ.cum_diff c d (X t i) (X t (i.val+1))
  rw [hx,hx,←segI (hmono t (Nat.lt_succ_self _)).le,Nat.cast_add,Nat.cast_one] at ht
  change c*((X t (i.val+1)-X t i)/π)+2*d*(∫ x, density Γ x ∂seg (X t i) (X t (i.val+1))) = W
  linarith only [ht]

end
end SN

/-! ## The alternating determinant for an even number of pieces -/

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann


namespace Track
variable {k m : ℕ} {c d W : ℝ} {w f : ℝ → ℝ}

lemma cont_arc (P : Track m w c d W) (hp : Per f) (hf : Integrable f circ) (i : ℕ) :
    Continuous fun t => ∫ x, f x ∂(P.cut t).arc i := by
  have hi := per_int hp hf
  have ht := intervalIntegral.continuous_primitive hi 0
  refine ((ht.comp (P.cont (i+1))).sub (ht.comp (P.cont i))).congr ?_
  intro t
  rw [Cuts.arc,segI ((P.cut t).step i).le]
  exact sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)).symm

lemma shift_arc (P : Track (k+1) w c d W) (hp : Per f) (i : Fin (k+1)) :
    (∫ x, f x ∂(P.cut W).arc i) =
      ∫ x, f x ∂(P.cut 0).arc (finRotate (k+1) i) := by
  rw [Cuts.arc,Cuts.arc]
  by_cases hi : i = Fin.last k
  · subst i
    rw [finRotate_last,Fin.val_last,Fin.val_zero,(P.cut W).last,P.shift,P.shift,(P.cut 0).last]
    have he {a b : ℝ} (hab : a ≤ b) :
        (∫ x, f x ∂seg (a+2*π) (b+2*π)) = ∫ x, f x ∂seg a b := by
      rw [segI (add_le_add_left hab _),segI hab,←intervalIntegral.integral_comp_add_right f]
      exact congrArg (fun g : ℝ → ℝ => ∫ x in a..b, g x) (funext fun x => hp x)
    exact he ((P.cut 0).step 0).le
  rw [P.shift,P.shift,finRotate_succ_apply,Fin.val_add_one,if_neg hi]

def means (P : Track m w c d W) (g : Fin m → ℝ → ℝ) (t : ℝ) :
    Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => ∫ x, g j x ∂(P.cut t).arc i

lemma det_zero (P : Track (k+1) w c d W) (hk : Odd k) (g : Fin (k+1) → ℝ → ℝ)
    (hp : ∀ i, Per (g i)) (hi : ∀ i, Integrable (g i) circ) :
    ∃ t ∈ Icc 0 W, ∃ a : Fin (k+1) → ℝ, a ≠ 0 ∧ (P.means g t).mulVec a = 0 := by
  have hc : Continuous (P.means g) := continuous_matrix fun i j => P.cont_arc (hp j) (hi j) i
  let D := fun t => (P.means g t).det
  have hs : P.means g W = (P.means g 0).submatrix (finRotate (k+1)) id := by
    ext i j;exact P.shift_arc (hp j) i
  have he : D W = -D 0 := by
    unfold D
    rw [hs,Matrix.det_permute,sign_finRotate,Nat.add_sub_cancel,hk.neg_one_pow];simp
  have hg : (0:ℝ) ∈ D '' Icc 0 W := by
    rcases le_total (D 0) 0 with h|h
    · exact intermediate_value_Icc P.pos.le hc.matrix_det.continuousOn
        (show (0:ℝ) ∈ Icc (D 0) (D W) from ⟨h,by linarith⟩)
    exact intermediate_value_Icc' P.pos.le hc.matrix_det.continuousOn
        (show (0:ℝ) ∈ Icc (D W) (D 0) from ⟨by linarith,h⟩)
  obtain ⟨t,ht,hD⟩ := hg
  exact ⟨t,ht,Matrix.exists_mulVec_eq_zero_iff.mpr hD⟩
end Track

end
end SN

/-! ## The variational estimate for a polynomial trace -/

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann


variable {f : ℝ → ℝ}

lemma poly_cs (hf : MemLp f 2 circ) (hm : (∫ x, f x ∂circ) = 0)
    (p : TrigPoly) : π * (∫ x, trigEval p x * f x ∂circ)^2 ≤ dirichletEnergy p * Q f := by
  obtain ⟨s,a,b,v,hv,he⟩ := poly p
  simp_rw [hv,add_mul]
  rw [integral_add ((int_two hf).const_mul _) (intPair (contLp (trigC _ _ _)) hf),
    integral_const_mul,hm,mul_zero,zero_add,trig_pair hf,he,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ pi_pos.le
  apply quad_cs
  intro t
  have hq : (∑ n ∈ s, qt f n) ≤ Q f :=
    (sum_qt hf).sum_le_tsum _ (fun n _ => qt_nn _ _)
  refine le_trans ?_ (add_le_add_right hq _)
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_nonneg ?_
  intro n _
  have hh := fr_pos n
  unfold qt pw
  field_simp
  nlinarith only [sq_nonneg (t*fr n*a n+A f n),sq_nonneg (t*fr n*b n+B f n)]

def charge (Γ : Set ℝ) (p : TrigPoly) (x : ℝ) := density Γ x * trigEval p x

variable {α : ℝ} {Γ : Set ℝ}
lemma chargeP (Γ p) : Per (charge Γ p) := (densityP _).mul (polyP _)

lemma ArcSet.lp (h : ArcSet α Γ) (p) : MemLp (charge Γ p) 2 circ :=
  mulCont h.box.lp (Tuple.eval_cont _)

lemma ArcSet.ratio (h : ArcSet α Γ) (p : TrigPoly)
    (hm : (∫ x, charge Γ p x ∂circ) = 0) (hb : 0 < bdryL2 Γ p) :
    π ≤ (dirichletEnergy p / bdryL2 Γ p) * Q (fun x =>
      (√(bdryL2 Γ p))⁻¹ * charge Γ p x) := by
  have hi := poly_cs (h.lp p) hm p
  have hh : (∫ x, trigEval p x * charge Γ p x ∂circ) = bdryL2 Γ p := by
    rw [bdryL2,h.integral];apply integral_congr_ae
    filter_upwards with x;unfold charge;ring
  rw [hh] at hi
  rw [Q_scale,inv_pow,sq_sqrt hb.le]
  field_simp;exact hi

lemma charge_supp (Γ p) (u : ℝ) (x) :
    u * charge Γ p x=0 ∨ density Γ x=1 := by
  rcases density01 Γ x with h|h
  · simp [charge,h]
  exact .inr h

end
end SN

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann


variable {m k : ℕ} {c d W α : ℝ} {Γ : Set ℝ}

lemma balanced_iff (C : Cuts m) (f : ℝ → ℝ) :
    C.balanced f ↔ ∀ i : Fin m, (∫ x, f x ∂C.arc i) = 0 := by
  simp only [Cuts.balanced,C.scale,avgH,mul_eq_zero,(C.pos _).ne',false_or]

lemma balanced_const {C : Cuts m} {f : ℝ → ℝ} (h : C.balanced f) (u : ℝ) :
    C.balanced (fun x => u*f x) := by
  rw [balanced_iff] at h ⊢;intro i;rw [integral_const_mul,h i,mul_zero]

lemma ArcSet.select (hΓ : ArcSet α Γ) (P : Track (k+1) (density Γ) c d W)
    (hk : Odd k) (u : Fin (k+1) → TrigPoly) :
    ∃ t ∈ Icc 0 W, ∃ a : Fin (k+1) → ℝ, a ≠ 0 ∧
      (P.cut t).balanced (charge Γ (∑ i, a i • u i)) := by
  obtain ⟨t,ht,a,ha,hb⟩ := P.det_zero hk (fun i => charge Γ (u i))
    (fun i => chargeP _ _) (fun i => int_two (hΓ.lp _))
  refine ⟨t,ht,a,ha,(balanced_iff ..).mpr ?_⟩
  intro i
  have hi (j) : Integrable (charge Γ (u j)) ((P.cut t).arc i) :=
    int_two (μ := seg ((P.cut t).x i) ((P.cut t).x (i.val+1))) (per_Lp (chargeP _ _) (hΓ.lp _) ((P.cut t).step i).le)
  have hh (x) : charge Γ (∑ j, a j • u j) x = ∑ j, a j * charge Γ (u j) x := by
    rw [charge,Tuple.eval_mix,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro j _;rw [charge,mul_left_comm]
  simp_rw [hh,integral_finsetSum _ (fun j _ => (hi j).const_mul _),integral_const_mul]
  have he := congrFun hb i
  rw [Matrix.mulVec,dotProduct] at he
  simpa only [Track.means,Matrix.of_apply,Pi.zero_apply,mul_comm] using he

def good (Γ : Set ℝ) (u : Fin m → TrigPoly) := ∀ a : Fin m → ℝ, a ≠ 0 →
    0 < bdryL2 Γ (∑ i, a i • u i)

def scores (k : ℕ) (Γ : Set ℝ) :=
  {z : ℝ | ∃ u : Fin (k+1) → TrigPoly, good Γ u ∧ z = rayleighMax k Γ u}

lemma ArcSet.choose (hΓ : ArcSet α Γ) (P : Track (k+1) (density Γ) c d W)
    (hk₀ : 3 ≤ k) (hk : Odd k) (ha : 0 < α) (ha' : α < 1) {z : ℝ}
    (hz : z ∈ scores k Γ) :
    ∃ t ∈ Icc 0 W, ∃ f, Eligible (P.cut t) (density Γ) f ∧ π ≤ z*Q f := by
  obtain ⟨u,hu,rfl⟩ := hz
  obtain ⟨t,ht,a,ha₀,hb⟩ := hΓ.select P hk u
  let p := ∑ i, a i • u i
  have hi : 0 < bdryL2 Γ p := hu a ha₀
  let v := (√(bdryL2 Γ p))⁻¹
  let f := fun x => v * charge Γ p x
  have he : Eligible (P.cut t) (density Γ) f := by
    refine ⟨?_,(hΓ.lp p).const_mul v,?_,Eventually.of_forall (charge_supp _ _ _),
      balanced_const hb v⟩
    · intro x;dsimp only [f];rw [chargeP _ _]
    simp only [f,mul_pow,integral_const_mul]
    change v^2*(∫ x, (density Γ x * trigEval p x)^2 ∂circ) ≤ 1
    rw [←hΓ.bdry p,show v^2 = (bdryL2 Γ p)⁻¹ by unfold v;rw [inv_pow,sq_sqrt hi.le],
      inv_mul_cancel₀ hi.ne']
  refine ⟨t,ht,f,he,?_⟩
  have hm : (∫ x, charge Γ p x ∂circ)=0 := by
    rw [←(P.cut t).sum_pull (chargeP _ _) (int_two (hΓ.lp _))]
    exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (hb i)
  have hsup : dirichletEnergy p/bdryL2 Γ p ≤ rayleighMax k Γ u :=
    le_csSup ((tuple_exists k hk₀ hk α ha ha' Γ hΓ.sub hΓ.meas hΓ.vol).2 u hu) ⟨a,ha₀,rfl⟩
  exact (hΓ.ratio p hm hi).trans (mul_le_mul_of_nonneg_right hsup (Qnn _))

end
end SN

/-! ## Weak limits with moving integration endpoints -/

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann


abbrev zone := Icc (0:ℝ) (2*π+2*π)
def pot (f : ℝ → ℝ) (t : ℝ) := ∫ x in (0:ℝ)..t, f x
variable {f : ℝ → ℝ} {x y : ℝ}

lemma pot_diff (hp : Per f) (hf : Integrable f circ) (x y : ℝ) :
    pot f y - pot f x = ∫ t in x..y, f t := by
  exact sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals
    (per_int hp hf _ _) (per_int hp hf _ _)).symm

lemma per_twice (hp : Per f) (hf : Integrable f circ) :
    (∫ t, f t ∂seg 0 (2*π+2*π)) = 2*∫ t, f t ∂circ := by
  rw [segI (add_nonneg tau.le tau.le),← intervalIntegral.integral_add_adjacent_intervals
    (per_int hp hf _ (2*π)) (per_int hp hf _ _),circ_shift hp,←segI tau.le,two_mul (∫ t, f t ∂circ)]

lemma pot_inc_le (hp : Per f) (hf : MemLp f 2 circ) (hn : (∫ t, f t ^2 ∂circ) ≤ 1)
    (hx : x ∈ zone) (hy : y ∈ zone) (hxy : x ≤ y) :
    |pot f y - pot f x| ≤ √2 * √(y-x) := by
  have hb : (∫ t, f t^2 ∂seg x y) ≤ 2 := by
    have hm : seg x y ≤ seg 0 (2*π+2*π) :=
      Measure.restrict_mono (Ioc_subset_Ioc hx.1 hy.2) le_rfl
    refine (integral_mono_measure hm (Eventually.of_forall fun t => sq_nonneg (f t))
      ((segInt (add_nonneg tau.le tau.le)).mpr (per_int (per_sq hp) hf.integrable_sq _ _))).trans ?_
    rw [per_twice (per_sq hp) hf.integrable_sq];linarith only [hn]
  have hc := cs_abs (per_Lp hp hf hxy) (memLp_const (1:ℝ))
  simp only [mul_one,one_pow,segOne hxy] at hc
  rw [pot_diff hp (int_two hf),←segI hxy]
  exact hc.trans (mul_le_mul_of_nonneg_right (sqrt_le_sqrt hb) (sqrt_nonneg _))

lemma pot_le (hp : Per f) (hf : MemLp f 2 circ) (hn : (∫ t, f t ^2 ∂circ) ≤ 1)
    (hx : x ∈ zone) (hy : y ∈ zone) :
    |pot f y - pot f x| ≤ √2 * √|y-x| := by
  rcases le_total x y with he|he
  · rw [abs_of_nonneg (sub_nonneg.mpr he)];exact pot_inc_le hp hf hn hx hy he
  rw [abs_sub_comm,abs_sub_comm y x,abs_of_nonneg (sub_nonneg.mpr he)]
  exact pot_inc_le hp hf hn hy hx he

lemma pot_large (hp : Per f) (hf : Integrable f circ) (hx : 2*π ≤ x) :
    pot f x = (∫ t, f t ∂circ) + (∫ t, f t ∂seg 0 (x-2*π)) := by
  rw [pot,←intervalIntegral.integral_add_adjacent_intervals (per_int hp hf _ (2*π))
    (per_int hp hf _ _),←segI tau.le,segI (sub_nonneg.mpr hx)]
  congr 1
  have he := intervalIntegral.integral_comp_add_right (a:=0) (b:=x-2*π) f (2*π)
  rw [zero_add,sub_add_cancel] at he
  rw [←he];exact congrArg (fun g : ℝ → ℝ => ∫ t in (0:ℝ)..(x-2*π), g t) (funext fun t => hp t)


variable {ι : Type} {F : Filter ι} {u : ι → ℝ → ℝ}

lemma pot_weak (hu : ∀ i, Per (u i)) (hi : ∀ i, MemLp (u i) 2 circ)
    (hp : Per f) (hf : MemLp f 2 circ) (hw : WeakTo circ F u f)
    (hx : x ∈ zone) : Tendsto (fun i => pot (u i) x) F (𝓝 (pot f x)) := by
  rcases le_total x (2*π) with h|h
  · simp only [pot,←segI hx.1]
    exact weak_seg hw le_rfl h
  simp_rw [pot_large hp (int_two hf) h,fun i => pot_large (hu i) (int_two (hi i)) h]
  exact (weak_const hw).add (weak_seg hw le_rfl (by linarith [hx.2]))

lemma pot_moving (hu : ∀ i, Per (u i)) (hi : ∀ i, MemLp (u i) 2 circ)
    (hb : ∀ i, (∫ t, u i t ^ 2 ∂circ) ≤ 1)
    (hp : Per f) (hf : MemLp f 2 circ) (hw : WeakTo circ F u f)
    {z : ι → ℝ} (hz : ∀ i, z i ∈ zone) (hx : x ∈ zone) (he : Tendsto z F (𝓝 x)) :
    Tendsto (fun i => pot (u i) (z i)) F (𝓝 (pot f x)) := by
  have ht : Tendsto (fun i => √2 * √|z i-x|) F (𝓝 0) := by
    simpa using ((he.sub_const x).abs.sqrt.const_mul (√2))
  have ha : Tendsto (fun i => pot (u i) (z i)-pot (u i) x) F (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero,Real.norm_eq_abs]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun i => abs_nonneg _) (fun i => pot_le (hu i) (hi i) (hb i) hx (hz i))
  simpa using ha.add (pot_weak hu hi hp hf hw hx)

lemma Track.balanced_limit {m : ℕ} {c d W : ℝ} {w : ℝ → ℝ}
    (P : Track m w c d W) [F.NeBot] {z : ι → ℝ} (hz : ∀ i, z i ∈ Icc 0 W)
    (hx : x ∈ Icc 0 W) (he : Tendsto z F (𝓝 x))
    (hu : ∀ i, Eligible (P.cut (z i)) w (u i))
    (hp : Per f) (hf : MemLp f 2 circ) (hw : WeakTo circ F u f) :
    (P.cut x).balanced f := by
  rw [balanced_iff]
  have ht (j : ℕ) (hj : j ≤ m) :
      Tendsto (fun i => pot (u i) ((P.cut (z i)).x j)) F (𝓝 (pot f ((P.cut x).x j))) :=
    pot_moving (fun i => (hu i).per) (fun i => (hu i).lp) (fun i => (hu i).bound)
      hp hf hw (fun i => P.bounds (hz i) j hj) (P.bounds hx j hj) (((P.cont j).tendsto x).comp he)
  intro j
  have hl := (ht (j.val+1) j.isLt).sub (ht j j.isLt.le)
  rw [Cuts.arc,segI ((P.cut x).step _).le,←pot_diff hp (int_two hf)]
  apply tendsto_nhds_unique hl
  have hv (i) : pot (u i) ((P.cut (z i)).x (j.val+1))-pot (u i) ((P.cut (z i)).x j) = 0 := by
    rw [pot_diff (hu i).per (int_two (hu i).lp),←segI ((P.cut (z i)).step j).le]
    exact (balanced_iff ..).mp (hu i).bal j
  simp only [hv]
  exact tendsto_const_nhds

end
end SN

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann


variable {m k : ℕ} {W c d α : ℝ} {Γ : Set ℝ} {f : ℝ → ℝ}

lemma closed_supp {ι : Type} {F : Filter ι} [F.NeBot] {u : ι → ℝ → ℝ}
    (hΓ : MeasurableSet Γ) (hf : MemLp f 2 circ) (hw : WeakTo circ F u f)
    (hs : ∀ i, ∀ᵐ x ∂circ, u i x=0 ∨ density Γ x=1) :
    ∀ᵐ x ∂circ, f x=0 ∨ density Γ x=1 := by
  let g := Γᶜ.indicator f
  have hg : MemLp g 2 circ := hf.indicator hΓ.compl
  have he (i) : (∫ x, u i x * g x ∂circ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hs i,density_eq Γ] with x h hh
    rcases h with h|h
    · simp [h]
    have hm : x ∈ Γ := (indicator_eq_one_iff_mem ℝ).mp (hh.symm.trans h)
    simp [g,hm]
  have hh : (∫ x, f x*g x ∂circ) = 0 := by
    apply tendsto_nhds_unique (hw _ hg)
    simp_rw [he];exact tendsto_const_nhds
  have hn : 0 ≤ (fun x => f x*g x) := by
    intro x
    by_cases hx : x ∈ Γ <;> simp [g,hx,mul_self_nonneg]
  have hz := (integral_eq_zero_iff_of_nonneg hn (intPair hf hg)).mp hh
  filter_upwards [hz,density_eq Γ] with x hx ht
  by_cases h : x ∈ Γ
  · simp [ht,h]
  left;simpa [g,h] using hx

lemma score_lower : BddBelow (scores k Γ) := by
  refine ⟨0,?_⟩;rintro _ ⟨u,hu,rfl⟩
  apply Real.sSup_nonneg
  rintro _ ⟨v,hv,rfl⟩
  exact div_nonneg (energy_nn _) (hu v hv).le

lemma score_nn : 0 ≤ steklovEig k Γ := by
  apply Real.sInf_nonneg
  rintro _ ⟨u,hu,rfl⟩
  apply Real.sSup_nonneg
  rintro _ ⟨v,hv,rfl⟩
  exact div_nonneg (energy_nn _) (hu v hv).le

lemma ArcSet.min_limit (hΓ : ArcSet α Γ) (ha : 0 < α) (ha' : α < 1)
    (hk₀ : 3 ≤ k) (hk : Odd k) (P : Track (k+1) (density Γ) c d W) :
    ∃ t ∈ Icc 0 W, ∃ f, Eligible (P.cut t) (density Γ) f ∧ π ≤ steklovEig k Γ * Q f := by
  have hn : (scores k Γ).Nonempty := by
    obtain ⟨u,hu⟩ := (tuple_exists k hk₀ hk α ha ha' Γ hΓ.sub hΓ.meas hΓ.vol).1
    exact ⟨_,u,hu,rfl⟩
  obtain ⟨z,_,hz,hs⟩ := exists_seq_tendsto_sInf hn score_lower
  choose y hy u hu hq using fun i => hΓ.choose P hk₀ hk ha ha' (hs i)
  let U := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨t,ht,he⟩ := ultra_limit U isCompact_Icc y hy
  obtain ⟨g,hg,hb,hw⟩ := weak_limit U u (fun i => (hu i).lp) (fun i => (hu i).bound)
  let f := wrap g
  have hf : MemLp f 2 circ := wrap_Lp hg
  have hv : WeakTo circ U u f := by
    intro v h
    have hh : (fun x => f x * v x) =ᵐ[circ] (fun x => g x * v x) :=
      (wrap_eq g).mul (EventuallyEq.refl _ v)
    rw [integral_congr_ae hh]
    exact hw _ h
  have hF : Eligible (P.cut t) (density Γ) f := by
    refine ⟨per_wrap _,hf,?_,closed_supp hΓ.meas hf hv (fun i => (hu i).supp),
      P.balanced_limit hy ht he hu (per_wrap _) hf hv⟩
    apply le_trans _ hb
    exact (integral_congr_ae ((wrap_eq g).mono (fun _ hx => congrArg (·^2) hx))).le
  have hl : Tendsto z (U : Filter ℕ) (𝓝 (steklovEig k Γ)) := hz.mono_left (Ultrafilter.of_le _)
  exact ⟨t,ht,f,hF,ge_of_tendsto (hl.mul (weak_Q (fun i => (hu i).lp) hf
    (fun i => (hu i).bound) hv)) (Eventually.of_forall hq)⟩

end
end SN

/-! ## The sharp bound and its equality case -/

namespace SN
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators RealInnerProductSpace
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann


theorem minimize {k : ℕ} (hk₀ : 3 ≤ k) (hk : Odd k) {α : ℝ} (ha : 0 < α) (ha' : α < 1)
    {Γ : Set ℝ} (hΓ : ArcSet α Γ) :
    steklovEig k (symArcs α (k+1)) ≤ steklovEig k Γ ∧
    (steklovEig k Γ = steklovEig k (symArcs α (k+1)) →
      ∃ φ : ℝ, Γ =ᵐ[volume] rotSet φ (symArcs α (k+1))) := by
  obtain ⟨r,hr,hm⟩ : ∃ r : ℕ, 0 < r ∧ k+1 = 2*r := by
    obtain ⟨n,hn⟩ := hk
    exact ⟨n+1,by omega,by omega⟩
  obtain ⟨c,d,h⟩ := tangent_exists ha ha'
  let L := c+d*(2*π*α)
  let W := L/r
  obtain ⟨P⟩ := exists_track hΓ ha h hr hm
  obtain ⟨t,_,f,hf,hl⟩ := hΓ.min_limit ha ha' hk₀ hk P
  have H : FitCut (P.cut t) (density Γ) f α c d W :=
    ⟨hf,densityP Γ,hΓ.box,P.even t,h,P.pos⟩
  have hp : 0 < L := h.pos ha
  have hu : steklovEig k (symArcs α (k+1)) * W ≤ π := by
    refine (mul_le_mul_of_nonneg_right (h.upper hr hm ha ha') H.pos.le).trans_eq ?_
    change (r*π/L)*(L/r) = π
    field_simp
  constructor
  · apply le_of_mul_le_mul_right _ H.pos
    exact hu.trans (hl.trans (mul_le_mul_of_nonneg_left H.le score_nn))
  intro he
  have hs : 0 < steklovEig k Γ := pos_of_mul_pos_left (pi_pos.trans_le hl) (Qnn f)
  rw [←he] at hu
  exact ⟨_,hΓ.rigid hr hm H (le_of_mul_le_mul_left (hu.trans hl) hs)⟩

end
end SN

open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

theorem OMA.solution : type_of% @OMA.S_disk_minimization_conjecture_odd_stecklov_neumann.main := by
  intro k hk₀ hk α ha ha' Γ hs hm hv
  obtain ⟨hl,hr⟩ := SN.minimize hk₀ hk ha ha' ⟨hs,hm,hv⟩
  refine ⟨hl,?_⟩
  intro he
  obtain ⟨φ,hφ⟩ := hr he
  exact ⟨φ,MeasureTheory.ae_eq_set.mp hφ⟩
