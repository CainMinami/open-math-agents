import OMAStatements.S_mo_307230_c2

open MeasureTheory Set OMA.S_mo_307230_c2
open scoped ENNReal

noncomputable section
namespace Counterexample

def stepFn (a b k : ℝ) : ℝ → ℝ := (Ioo a b).indicator (fun _ => k)

lemma stepLp (a b k : ℝ) (p : ℝ≥0∞) : MemLp (stepFn a b k) p volume :=
  memLp_indicator_const p measurableSet_Ioo k (Or.inr (by simp))

lemma stepInt (a b k : ℝ) : Integrable (stepFn a b k) :=
  memLp_one_iff_integrable.mp (stepLp a b k 1)

lemma stepIntegral (a b k : ℝ) :
    (∫ x, stepFn a b k x) = max (b - a) 0 * k := by
  rw [stepFn, integral_indicator measurableSet_Ioo, setIntegral_const,
    Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal', smul_eq_mul]

def prim (d : ℝ → ℝ) (x : ℝ) := ∫ t in Iic x, d t

lemma traceInterval (b : ℝ) (d : ℝ → ℝ)
    (hp : MemLp d (ENNReal.ofReal 4) volume) (hi : Integrable d)
    (hz : (∫ t, d t) = 0) (hs : ∀ t ∉ Ioo 0 b, d t = 0) :
    ZeroTrace (Ioo 0 b) 4 (prim d) d := by
  refine ⟨hp, hi, hz, Filter.Eventually.of_forall hs, fun _ => rfl, ?_⟩
  intro x hx
  unfold prim
  by_cases h : x ≤ 0
  · apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    exact hs t (fun ht' => (not_lt.mpr (le_trans ht h)) ht'.1)
  · have hb : b ≤ x := le_of_not_gt fun h' => hx ⟨lt_of_not_ge h, h'⟩
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, hz]
    intro t ht
    exact hs t (fun ht' => ht (le_trans ht'.2.le hb))

def du := stepFn 0 1 2 - stepFn 2 3 2
def dv := stepFn 0 1 1 - stepFn 1 2 1
def g := stepFn 0 1 8 - stepFn 2 3 8

lemma hu : ZeroTrace (Ioo 0 3) 4 (prim du) du := by
  apply traceInterval
  · exact (stepLp _ _ _ _).sub (stepLp _ _ _ _)
  · exact (stepInt _ _ _).sub (stepInt _ _ _)
  · unfold du
    simp only [Pi.sub_apply, integral_sub (stepInt _ _ _) (stepInt _ _ _), stepIntegral]
    norm_num
  · intro x hx
    simp only [mem_Ioo] at hx
    simp [du, stepFn, indicator_of_notMem (show x ∉ Ioo (0 : ℝ) 1 from by
      simp only [mem_Ioo]; grind), indicator_of_notMem (show x ∉ Ioo (2 : ℝ) 3 from by
      simp only [mem_Ioo]; grind)]

lemma hv : ZeroTrace (Ioo 0 2) 4 (prim dv) dv := by
  apply traceInterval
  · exact (stepLp _ _ _ _).sub (stepLp _ _ _ _)
  · exact (stepInt _ _ _).sub (stepInt _ _ _)
  · unfold dv
    simp only [Pi.sub_apply, integral_sub (stepInt _ _ _) (stepInt _ _ _), stepIntegral]
    norm_num
  · intro x hx
    simp only [mem_Ioo] at hx
    simp [dv, stepFn, indicator_of_notMem (show x ∉ Ioo (0 : ℝ) 1 from by
      simp only [mem_Ioo]; grind), indicator_of_notMem (show x ∉ Ioo (1 : ℝ) 2 from by
      simp only [mem_Ioo]; grind)]


/- On the three successive unit intervals the slopes are (2,0,-2)
and (1,-1,0). The flux of the first is (8,0,-8). -/
lemma profiles (x : ℝ) :
    |du x| ^ ((4 : ℝ) - 2) * du x = g x ∧
    |dv x| ^ ((4 : ℝ) - 2) * dv x * dv x = stepFn 0 1 1 x + stepFn 1 2 1 x ∧
    g x * dv x = stepFn 0 1 8 x ∧
    (x ∈ Ioo (0 : ℝ) 2 → x ≠ 1 → du x - dv x = 1) := by
  rw [show (4 : ℝ) - 2 = 2 by norm_num, Real.rpow_two, Real.rpow_two, sq_abs, sq_abs]
  simp only [du, dv, g, Pi.sub_apply, stepFn, indicator, mem_Ioo]
  split_ifs <;> norm_num <;> grind

lemma solves : WeakSolution (Ioo 0 3) 4 g (prim du) du := by
  refine ⟨hu, ?_⟩
  intro z dz _
  simp_rw [fun x => (profiles x).1]

lemma fails : ¬ WeakSolution (Ioo 0 2) 4 g (prim dv) dv := by
  intro h
  have he := h.2 _ _ hv
  simp_rw [fun x => (profiles x).2.1, fun x => (profiles x).2.2.1] at he
  rw [integral_add (stepInt _ _ _) (stepInt _ _ _), stepIntegral, stepIntegral,
    stepIntegral] at he
  norm_num at he

lemma fourth (x : ℝ) : |x| ^ (4 : ℝ) = x ^ 4 := by
  calc
    _ = |x| ^ (4 : ℕ) := by simp
    _ = x ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, pow_mul]

lemma energyInt (d : ℝ → ℝ) (hd : MemLp d (ENNReal.ofReal 4) volume) :
    Integrable (fun x => |du x - d x| ^ (4 : ℝ)) := by
  have hi := (hu.1.sub hd).integrable_norm_rpow (by norm_num) ENNReal.ofReal_ne_top
  simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4), Pi.sub_apply,
    Real.norm_eq_abs] using hi

/- The tangent inequality at residual slope 1 has a linear term
whose integral vanishes for every zero-trace competitor. -/
lemma nearest : IsProjection (Ioo 0 2) 4 du (prim dv) dv := by
  refine ⟨hv, ?_⟩
  intro w dw hw
  have hlin : Integrable (fun x => 4 * (dv x - dw x)) :=
    (hv.2.1.sub hw.2.1).const_mul (4 : ℝ)
  have hzero : (∫ x, 4 * (dv x - dw x)) = 0 := by
    rw [integral_const_mul, integral_sub hv.2.1 hw.2.1, hv.2.2.1, hw.2.2.1]
    norm_num
  calc
    _ = ∫ x, (|du x - dv x| ^ (4 : ℝ) + 4 * (dv x - dw x)) := by
      rw [integral_add (energyInt _ hv.1) hlin, hzero, add_zero]
    _ ≤ _ := by
      apply integral_mono_ae ((energyInt _ hv.1).add hlin) (energyInt _ hw.1)
      filter_upwards [hv.2.2.2.1, hw.2.2.2.1, volume.ae_ne (1 : ℝ)] with x hx hy h1
      simp only [Pi.add_apply, fourth]
      by_cases h : x ∈ Ioo (0 : ℝ) 2
      · have he := (profiles x).2.2.2 h h1
        rw [he]
        nlinarith [sq_nonneg ((du x - dw x)^2 - 1), sq_nonneg (du x - dw x - 1)]
      · simp [hx h, hy h]

end Counterexample

open Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307230_c2.main) := by
  intro h
  apply fails
  exact h (Ioo 0 3) (Ioo 0 2) isOpen_Ioo (Metric.isBounded_Ioo _ _) isOpen_Ioo
    (Ioo_subset_Ioo le_rfl (by norm_num)) 4 (by norm_num) g (prim du) du (prim dv) dv
    ((stepLp _ _ _ _).sub (stepLp _ _ _ _)) solves nearest

