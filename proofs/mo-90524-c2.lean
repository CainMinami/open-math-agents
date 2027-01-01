import OMAStatements.S_mo_90524_c2

open MeasureTheory Polynomial Finset Filter Topology
open OMA.S_mo_90524_c2
noncomputable section
namespace Lanczos
variable {n : ℕ}

def cost (v : V n) (x : ℝ) (b : V (n+1)) : ℝ :=
  ∑ i, |(Lagrange.basis univ v i).eval x * (b 0 / b i.succ)|

lemma obstruction (v : V n) (hv : StrictMono v) (x : ℝ) (b : V (n+1))
    (hb : ∀ i, b i ≠ 0) (hc : cost v x b < 2)
    (k : ℕ) (hk : k ≤ n) (w : V (n+1))
    (hw : inKrylov (Fin.cons x v) b k w) :
    5 * (w 0)^2 ≤ 4 * energy w := by
  obtain ⟨p, hp, hw⟩ := hw
  have hd : p.degree < (univ : Finset (Fin n)).card := by
    simpa using hp.trans_le (Nat.cast_le.mpr hk : (k : WithBot ℕ) ≤ n)
  have he := congrArg (fun f : ℝ[X] => f.eval x)
    (Lagrange.eq_interpolate (hv.injective.injOn (s := ↑(univ : Finset (Fin n)))) hd)
  simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C] at he
  have idw : w 0 = ∑ i, (Lagrange.basis univ v i).eval x * (b 0 / b i.succ) * w i.succ := by
    rw [hw 0, Fin.cons_zero, he, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [hw i.succ, Fin.cons_succ]
    field_simp [hb i.succ]
  let S := ∑ i : Fin n, (w i.succ)^2
  have hs : 0 ≤ S := by unfold S; positivity
  have bound : |w 0| ≤ 2 * Real.sqrt S := by
    rw [idw]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right hc.le (Real.sqrt_nonneg S)))
    unfold cost
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (single_le_sum (f := fun j : Fin n => (w j.succ)^2)
      (fun j _ => sq_nonneg _) hi)
  have h := pow_le_pow_left₀ (abs_nonneg _) bound 2
  rw [sq_abs, mul_pow, Real.sq_sqrt hs] at h
  unfold energy
  rw [Fin.sum_univ_succ]
  change 5 * (w 0)^2 ≤ 4 * ((w 0)^2 + S)
  linarith

lemma full {d : ℕ} (a b : V d) (ha : StrictMono a) (hb : ∀ i, b i ≠ 0)
    (w : V d) : inKrylov a b d w := by
  let r := fun i => w i / b i
  have hi : Set.InjOn a ↑(univ : Finset (Fin d)) := ha.injective.injOn
  refine ⟨Lagrange.interpolate univ a r, ?_, fun i => ?_⟩
  · simpa using Lagrange.degree_interpolate_lt r hi
  · rw [Lagrange.eval_interpolate_at_node r hi (mem_univ i)]
    exact (div_mul_cancel₀ _ (hb i)).symm

variable [NeZero n]

lemma small (v : V n) (hv : StrictMono v) (b : V (n+1)) (hb : ∀ i, b i ≠ 0)
    (hle : |b 0| ≤ |b (Fin.succ (0 : Fin n))|) : cost v (v 0) b < 2 := by
  have hi : Set.InjOn v ↑(univ : Finset (Fin n)) := hv.injective.injOn
  unfold cost
  rw [sum_eq_single_of_mem 0 (mem_univ _)]
  · rw [Lagrange.eval_basis_self hi (mem_univ _), one_mul, abs_div]
    exact lt_of_le_of_lt ((div_le_one (abs_pos.mpr (hb _))).mpr hle) (by norm_num)
  · intro i _ h
    rw [Lagrange.eval_basis_of_ne h (mem_univ _), zero_mul, abs_zero]


def good (v : V n) (x : ℕ → ℝ) (m : ℕ) : Set (V (n+1)) :=
  {b | ∀ i, b i ≠ 0} ∩ ⋂ j ≥ m, {b | cost v (x j) b < 2}

lemma freq (v : V n) (hv : StrictMono v) (x : ℕ → ℝ) (hx : Tendsto x atTop (𝓝 (v 0)))
    (μ : Measure (V (n+1))) [IsProbabilityMeasure μ] (hn : ∀ᵐ b ∂μ, ∀ i, b i ≠ 0)
    (hs : μ {b | |b 0| ≤ |b (Fin.succ (0 : Fin n))|} =
      μ {b | |b (Fin.succ (0 : Fin n))| ≤ |b 0|})
    (q : ENNReal) (hq : q < 1/2) : ∀ᶠ m in atTop, q < μ (good v x m) := by
  let A : Set (V (n+1)) := {b | |b 0| ≤ |b (Fin.succ (0 : Fin n))|}
  let B : Set (V (n+1)) := {b | |b (Fin.succ (0 : Fin n))| ≤ |b 0|}
  have hab : A ∪ B = Set.univ := Set.eq_univ_of_forall fun b => le_total |b 0| |b (Fin.succ (0 : Fin n))|
  have hA : 1/2 ≤ μ A := by
    rw [ENNReal.div_le_iff (by norm_num) (by norm_num), mul_two]
    have h := measure_union_le (μ := μ) A B
    change μ A = μ B at hs
    rwa [hab, measure_univ, ← hs] at h
  have hm : Monotone (good v x) := by
    intro m l h b hb
    exact ⟨hb.1, Set.mem_iInter₂.mpr fun j hj =>
      Set.mem_iInter₂.mp hb.2 j (h.trans hj)⟩
  have hu : μ A ≤ μ (⋃ m, good v x m) := by
    apply measure_mono_ae
    filter_upwards [hn] with b hb
    intro h
    have hc : Continuous (fun t => cost v t b) := by
      unfold cost
      exact continuous_finsetSum _ fun i _ =>
        ((Lagrange.basis univ v i).continuous.mul continuous_const).abs
    obtain ⟨m, ht⟩ := eventually_atTop.1
      ((hc.continuousAt.tendsto.comp hx).eventually (gt_mem_nhds (small v hv b hb h)))
    exact Set.mem_iUnion.mpr ⟨m, hb, Set.mem_iInter₂.mpr ht⟩
  rw [hm.measure_iUnion] at hu
  obtain ⟨m, h⟩ := lt_iSup_iff.mp (hq.trans_le (hA.trans hu))
  exact eventually_atTop.2 ⟨m, fun j hj => h.trans_le (measure_mono (hm hj))⟩

omit [NeZero n] in
lemma measurable_good (v : V n) (x : ℕ → ℝ) (m : ℕ) : MeasurableSet (good v x m) := by
  apply MeasurableSet.inter
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      (measurableSet_eq_fun (measurable_pi_apply i) measurable_const).compl
  · refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt ?_ measurable_const
    unfold cost
    fun_prop

lemma ordered (v : V n) (hv : StrictMono v) (t : ℝ) (ht : t < v 0) :
    StrictMono (Fin.cons t v : V (n+1)) := by
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact False.elim (lt_irrefl _ hij)
    | succ j =>
      simp only [Fin.cons_zero, Fin.cons_succ]
      exact ht.trans_le (hv.monotone (Fin.zero_le j))
  | succ i =>
    cases j using Fin.cases with
    | zero => exact False.elim (not_lt_of_ge (Fin.zero_le _) hij)
    | succ j =>
      simp only [Fin.cons_succ]
      exact hv (Fin.succ_lt_succ_iff.mp hij)

end Lanczos
open Lanczos

theorem OMA.solution : type_of% @OMA.S_mo_90524_c2.main := by
  intro n hn μ hμ hb hs ε he q hq
  let c : ℝ := ε / (2 * n)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hc : 0 < c := by unfold c; positivity
  let v : V n := fun i => 1 + c * i.val
  have hv : StrictMono v := by
    intro i j hij
    exact add_lt_add_right (mul_lt_mul_of_pos_left (by exact_mod_cast (show i.val < j.val from hij)) hc) _
  have h0 : v 0 = 1 := by simp [v]
  let x : ℕ → ℝ := fun m => 1 - 1 / ((m : ℝ) + 1)
  have hx : Tendsto x atTop (𝓝 (v 0)) := by
    rw [h0]
    simpa [x] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨m, hm, hp, hl⟩ := ((freq v hv x hx μ hb hs q hq).and
    ((hx.eventually (lt_mem_nhds (show 0 < v 0 by rw [h0]; norm_num))).and
      (hx.eventually (lt_mem_nhds (show 1 - ε/2 < v 0 by rw [h0]; linarith))))).exists
  have hlt : x m < v 0 := by
    rw [h0]
    exact sub_lt_self _ (by positivity : 0 < 1 / ((m : ℝ) + 1))
  let a : V (n+1) := Fin.cons (x m) v
  have ha : StrictMono a := ordered v hv _ hlt
  have ha0 : a 0 = x m := Fin.cons_zero _ _
  have hu : ∀ i, a i ≤ a 0 + ε := by
    intro i
    cases i using Fin.cases with
    | zero => linarith
    | succ i =>
      have hi : (i.val : ℝ) < n := by exact_mod_cast i.isLt
      have hcn : c * n = ε/2 := by unfold c; field_simp
      rw [ha0]
      change (Fin.cons (x m) v : V (n+1)) i.succ ≤ _
      rw [Fin.cons_succ]
      unfold v
      linarith [mul_lt_mul_of_pos_left hi hc]
  refine ⟨a, ha, ha0.symm ▸ hp, ?_, ?_, good v x m, measurable_good v x m, hm, ?_⟩
  · intro b
    unfold energy
    rw [mul_sum, mul_sum]
    exact ⟨sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (ha.monotone (Fin.zero_le i)) (sq_nonneg _),
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hu i) (sq_nonneg _)⟩
  · filter_upwards [hb] with b h
    exact full a b ha h
  · intro b h
    exact ⟨h.1, obstruction v hv (x m) b h.1 (Set.mem_iInter₂.mp h.2 m le_rfl)⟩
