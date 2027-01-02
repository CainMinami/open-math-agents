import OMAStatements.S_mo_381228_c2

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

noncomputable section
namespace Chaos

abbrev V (n : ℕ) := Fin n → ℝ
abbrev γ := gaussianReal 0 1
abbrev P (n : ℕ) : Measure (V n) := Measure.pi fun _ : Fin n => γ

variable {n : ℕ}

instance gauss (n : ℕ) : IsGaussian (P n) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  have h : (P n).map e.symm = stdGaussian (EuclideanSpace ℝ (Fin n)) :=
    map_pi_eq_stdGaussian
  apply (isGaussian_map_equiv_iff e.symm).mp
  rw [h]
  infer_instance

lemma center (n : ℕ) : ∫ x, x ∂P n = 0 := by
  ext i
  let L : V n →L[ℝ] ℝ := ContinuousLinearMap.proj i
  change L (∫ x, x ∂P n) = 0
  rw [← IsGaussian.integral_dual]
  change ∫ x, x i ∂P n = 0
  simp [P, γ, integral_eval]

def lin (c : V n) : V n →L[ℝ] ℝ :=
  ∑ i, c i • (ContinuousLinearMap.proj i : V n →L[ℝ] ℝ)

lemma lin_eq (c x : V n) : lin c x = ∑ i, c i * x i := by
  simp [lin]

def energy (c : V n) := ∑ i, c i ^ 2

lemma var_lin (c : V n) : Var[lin c; P n] = energy c := by
  have he : ⇑(lin c) = ∑ i, fun x : V n => c i * x i := by
    ext x
    simp [lin_eq]
  rw [he, variance_sum_pi (X := fun i x => c i * x)]
  · change ∑ i, Var[fun x => c i * id x; γ] = _
    simp_rw [variance_const_mul, variance_id_gaussianReal]
    simp [energy]
  · exact fun i => IsGaussian.memLp_two_id.const_mul _

lemma intEven {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (k : ℕ) (hf : MemLp f ↑(2*k) μ) :
    Integrable (fun x => f x ^ (2*k)) μ := by
  simpa only [Real.norm_eq_abs, (even_two_mul k).pow_abs] using hf.integrable_norm_pow'

def M (k : ℕ) := ∫ x, x ^ (2*k) ∂γ

lemma M_nonneg (k : ℕ) : 0 ≤ M k :=
  integral_nonneg fun x => (even_two_mul k).pow_nonneg x

lemma M_one : M 1 = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (by fun_prop), integral_id_gaussianReal] at h
  simpa [M, γ] using h

lemma M_bound : ∃ A : ℝ, 1 ≤ A ∧ ∀ k : ℕ, 1 ≤ k → M k ≤ (A * k) ^ k := by
  obtain ⟨t, ht, h⟩ := IsGaussian.exists_integrable_exp_sq γ
  simp only [Real.norm_eq_abs, sq_abs] at h
  let J := ∫ x, Real.exp (t * x^2) ∂γ
  let B := max 1 J
  have hB : 1 ≤ B := le_max_left _ _
  refine ⟨max 1 (B / t), le_max_left _ _, fun k hk => ?_⟩
  have hint : Integrable (fun x => x ^ (2*k)) γ :=
    intEven k (IsGaussian.memLp_id γ _ (ENNReal.natCast_ne_top _))
  have haux : t^k * M k ≤ J * (k.factorial : ℝ) := by
    unfold M J
    rw [← integral_const_mul, ← integral_mul_const]
    refine integral_mono (hint.const_mul _) (h.mul_const _) fun x => ?_
    rw [pow_mul, ← mul_pow]
    exact (div_le_iff₀ (by positivity : 0 < (k.factorial : ℝ))).mp
      (Real.pow_div_factorial_le_exp _ (by positivity) _)
  have hf : (k.factorial : ℝ) ≤ (k : ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
  have hj : J ≤ B^k := (le_max_right 1 J).trans (by simpa only [pow_one] using pow_le_pow_right₀ hB hk)
  apply le_of_mul_le_mul_left _ (pow_pos ht k)
  calc
    _ ≤ J * (k.factorial : ℝ) := haux
    _ ≤ B^k * (k : ℝ)^k := mul_le_mul hj hf (by positivity) (by positivity)
    _ = t^k * (B / t * k)^k := by rw [← mul_pow, ← mul_pow]; congr 1; field_simp
    _ ≤ _ := by gcongr; exact le_max_right _ _

lemma energy_nn (c : V n) : 0 ≤ energy c := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma lin_moment (c : V n) (k : ℕ) :
    ∫ x, lin c x ^ (2*k) ∂P n = energy c ^ k * M k := by
  let r := √(energy c)
  have hr : r^2 = energy c := Real.sq_sqrt (energy_nn c)
  have hm : (P n).map (lin c) = γ.map (r * ·) := by
    rw [IsGaussian.map_eq_gaussianReal, IsGaussian.integral_dual, center, map_zero,
      var_lin, gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    exact (Real.coe_toNNReal _ (energy_nn c)).trans hr.symm
  calc
    _ = ∫ t, t ^ (2*k) ∂(P n).map (lin c) :=
      (integral_map (by fun_prop) (by fun_prop)).symm
    _ = _ := by
      rw [hm, integral_map (by fun_prop) (by fun_prop)]
      simp_rw [mul_pow, pow_mul r, hr, integral_const_mul]
      rfl

lemma lin_int (c : V n) (k : ℕ) :
    Integrable (fun x => lin c x ^ (2*k)) (P n) :=
  intEven k (IsGaussian.memLp_dual _ _ _ (ENNReal.natCast_ne_top _))

def Q (a : Fin n → V n) (x : V n) := ∑ i, ∑ j, a i j * x i * x j

lemma Q_lp (a : Fin n → V n) (p : ℝ≥0∞) (hp : p ≠ ∞) : MemLp (Q a) p (P n) := by
  have : ENNReal.HolderTriple (2*p) (2*p) p := by
    constructor
    rw [ENNReal.mul_inv (by simp) (by simp), ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  have h (i : Fin n) : MemLp (fun x : V n => x i) (2*p) (P n) :=
    (IsGaussian.memLp_id γ _ (ENNReal.mul_ne_top (by simp) hp)).comp_measurePreserving
      (measurePreserving_eval (μ := fun _ : Fin n => γ) i)
  unfold Q
  exact memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ =>
    (h j).mul' ((h i).const_mul _)

lemma lin_zero {c : V n} (h : energy c = 0) (x : V n) : lin c x = 0 := by
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (f := fun i => c i ^ 2) (fun _ _ => sq_nonneg _)).mp h
  rw [lin_eq]
  exact Finset.sum_eq_zero fun i hi => by rw [sq_eq_zero_iff.mp (hz i hi), zero_mul]

def rows (b : Fin n → V n) (x : V n) : V n := fun i => lin (b i) x

lemma rows_one (b : Fin n → V n) :
    (∫ x, energy (rows b x) ∂P n) = ∑ i, energy (b i) := by
  unfold energy rows
  rw [integral_finsetSum _ (fun i _ => lin_int (b i) 1)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa only [M_one, mul_one, pow_one, energy] using lin_moment (b i) 1

/-- Apply Jensen with the squared row norms as weights. -/
lemma rows_bound (b : Fin n → V n) (k : ℕ) (hk : 1 ≤ k) :
    (∫ x, energy (rows b x) ^ k ∂P n) ≤ (∑ i, energy (b i)) ^ k * M k := by
  let s := fun i => energy (b i)
  let S := ∑ i, s i
  have hs (i) : 0 ≤ s i := energy_nn _
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => hs i
  rcases hS.eq_or_lt with hz | hpos
  · have h0 := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (f := s) (fun i _ => hs i)).mp hz.symm
    have he (x : V n) : energy (rows b x) = 0 := by
      unfold energy rows
      exact Finset.sum_eq_zero fun i hi => by rw [lin_zero (h0 i hi), zero_pow (by decide : 2 ≠ 0)]
    change _ ≤ S^k * M k
    simp [he, ← hz, show k ≠ 0 by omega]
  let w := fun i => s i / S
  let f := fun i (x : V n) => lin (b i) x ^ 2 / s i
  have hw (i) : 0 ≤ w i := div_nonneg (hs i) hpos.le
  have hw1 : ∑ i, w i = 1 := by
    unfold w
    rw [← Finset.sum_div, div_self hpos.ne']
  have hf (i) : Integrable (fun x => w i * f i x ^ k) (P n) := by
    simp only [f, div_pow, ← pow_mul]
    exact ((lin_int (b i) k).div_const _).const_mul _
  have hpoint (x : V n) :
      energy (rows b x) ^ k ≤ S^k * ∑ i, w i * f i x ^ k := by
    have e : energy (rows b x) = S * ∑ i, w i * f i x := by
      unfold energy rows
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : s i = 0
      · simp [w, hi, lin_zero (c := b i) hi]
      · unfold w f
        field_simp
    rw [e, mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (convexOn_pow (𝕜 := ℝ) k).map_sum_le (t := Finset.univ)
      (w := w) (p := fun i => f i x) (fun i _ => hw i) hw1
      (fun i _ => Set.mem_Ici.mpr (div_nonneg (sq_nonneg _) (hs i)))
  calc
    _ ≤ ∫ x, S^k * ∑ i, w i * f i x ^ k ∂P n :=
      integral_mono_of_nonneg (ae_of_all _ fun x => pow_nonneg (energy_nn _) _)
        ((integrable_finsetSum _ (fun i _ => hf i)).const_mul _) (ae_of_all _ hpoint)
    _ = S^k * ∑ i, w i * M k := by
      rw [integral_const_mul, integral_finsetSum _ fun i _ => hf i]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [f, div_pow, ← pow_mul, integral_const_mul, integral_div, lin_moment]
      change w i * (s i ^ k * M k / s i ^ k) = _
      by_cases hi : s i = 0
      · simp [w, hi]
      · field_simp
    _ = _ := by rw [← Finset.sum_mul, hw1, one_mul]

abbrev PP (n : ℕ) := (P n).prod (P n)
def diffQ (a : Fin n → V n) (z : V n × V n) := Q a z.1 - Q a z.2
def symm (a : Fin n → V n) (i j : Fin n) := a i j + a j i

lemma diff_int (a : Fin n → V n) (k : ℕ) :
    Integrable (fun z => diffQ a z ^ (2*k)) (PP n) := by
  have h := Q_lp a ↑(2*k) (ENNReal.natCast_ne_top _)
  apply intEven k
  exact (h.comp_measurePreserving measurePreserving_fst).sub
    (h.comp_measurePreserving measurePreserving_snd)

/-- A π/4 rotation turns the difference of two copies into a bilinear form. -/
lemma rotate_diff (a : Fin n → V n) (z : V n × V n) :
    diffQ a (ContinuousLinearMap.rotation (π/4) z) =
    lin (rows (symm a) z.1) z.2 := by
  calc
    _ = ∑ i, ∑ j, (a i j * z.1 j * z.2 i + a i j * z.1 i * z.2 j) := by
      simp only [diffQ, Q, ContinuousLinearMap.rotation_apply, Real.cos_pi_div_four,
        Real.sin_pi_div_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring_nf
      norm_num [Real.sq_sqrt]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j => a i j * z.1 i * z.2 j)]
      simp only [lin_eq, rows, symm, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring

def D (a : Fin n → V n) (k : ℕ) := ∫ z, diffQ a z ^ (2*k) ∂PP n

lemma D_formula (a : Fin n → V n) (k : ℕ) :
    D a k = (∫ x, energy (rows (symm a) x) ^ k ∂P n) * M k := by
  let R : V n × V n →L[ℝ] V n × V n := ContinuousLinearMap.rotation (π/4)
  have hR : MeasurePreserving R (PP n) (PP n) :=
    ⟨by fun_prop, IsGaussian.map_rotation_eq_self (center n) _⟩
  have hi := diff_int a k
  have hi' := (hR.integrable_comp hi.aestronglyMeasurable).mpr hi
  calc
    _ = ∫ z, diffQ a (R z) ^ (2*k) ∂PP n := by
      unfold D
      conv => lhs; rw [← hR.map_eq]
      exact integral_map hR.measurable.aemeasurable
        (by rw [hR.map_eq]; exact hi.aestronglyMeasurable)
    _ = _ := by
      rw [integral_prod (fun z => diffQ a (R z) ^ (2*k)) hi']
      simp only [R, rotate_diff, lin_moment, integral_mul_const]

lemma D_bound (a : Fin n → V n) (k : ℕ) (hk : 1 ≤ k) :
    D a k ≤ D a 1 ^ k * M k ^ 2 := by
  rw [D_formula, D_formula, M_one, mul_one]
  simp only [pow_one, rows_one]
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (rows_bound _ k hk) (M_nonneg k)

def T (a : Fin n → V n) := ∫ x, Q a x ^ 2 ∂P n

lemma T_nn (a : Fin n → V n) : 0 ≤ T a := integral_nonneg fun _ => sq_nonneg _

lemma Q_int (a : Fin n → V n) (k : ℕ) :
    Integrable (fun x => Q a x ^ (2*k)) (P n) :=
  intEven k (Q_lp a _ (ENNReal.natCast_ne_top _))

lemma D_one (a : Fin n → V n) : D a 1 ≤ 4 * T a := by
  have hi : Integrable (fun x => Q a x ^ 2) (P n) := Q_int a 1
  have h₁ := hi.comp_fst (P n)
  have h₂ := hi.comp_snd (P n)
  calc
    _ ≤ ∫ z, 2 * (Q a z.1 ^ 2 + Q a z.2 ^ 2) ∂PP n := by
      refine integral_mono (diff_int a 1) ((h₁.add h₂).const_mul _) fun z => ?_
      simp only [diffQ, mul_one]
      nlinarith [sq_nonneg (Q a z.1 + Q a z.2)]
    _ = _ := by
      rw [integral_const_mul, integral_add h₁ h₂, integral_prod _ h₁, integral_prod _ h₂]
      simp [T]
      ring

lemma split_pow (u m : ℝ) (k : ℕ) :
    u ^ (2*k) ≤ 4^k * ((u-m) ^ (2*k) + (m^2)^k) := by
  rw [pow_mul, pow_mul, mul_add, ← mul_pow, ← mul_pow]
  by_cases h : u^2 ≤ 4 * (u-m)^2
  · exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (sq_nonneg _) h _) (by positivity)
  · have h' : u^2 ≤ 4 * m^2 := by nlinarith [sq_nonneg (u-2*m)]
    exact le_add_of_nonneg_of_le (by positivity) (pow_le_pow_left₀ (sq_nonneg _) h' _)

/-- Jensen in the independent copy controls the centered part. The mean is
bounded separately by the second moment, so the trace need not vanish. -/
lemma symmetrize (a : Fin n → V n) (k : ℕ) :
    (∫ x, Q a x ^ (2*k) ∂P n) ≤ 4^k * (D a k + T a ^ k) := by
  let m := ∫ x, Q a x ∂P n
  have hi : Integrable (Q a) (P n) :=
    memLp_one_iff_integrable.mp (Q_lp a _ (by simp))
  have hm : m^2 ≤ T a := by
    exact Even.convexOn_pow (even_two_mul 1) |>.map_integral_le
      (by fun_prop) isClosed_univ (ae_of_all _ fun _ => Set.mem_univ _) hi (Q_int a 1)
  have hx (x : V n) :
      (Q a x - m) ^ (2*k) ≤ ∫ y, diffQ a (x,y) ^ (2*k) ∂P n := by
    have hlp : MemLp (fun y => Q a x - Q a y) ↑(2*k) (P n) :=
      (memLp_const (Q a x)).sub (Q_lp a _ (ENNReal.natCast_ne_top _))
    have h := ((even_two_mul k).convexOn_pow (𝕜 := ℝ)).map_integral_le
      (f := fun y => Q a x - Q a y)
      (by fun_prop) isClosed_univ (ae_of_all _ fun _ => Set.mem_univ _)
      ((integrable_const (Q a x)).sub hi) (intEven k hlp)
    rw [integral_sub (integrable_const _) hi] at h
    simpa only [integral_const, probReal_univ, one_smul, diffQ, m] using h
  have hD : Integrable (fun x => ∫ y, diffQ a (x,y) ^ (2*k) ∂P n) (P n) :=
    (diff_int a k).integral_prod_left
  calc
    _ ≤ ∫ x, 4^k * ((∫ y, diffQ a (x,y) ^ (2*k) ∂P n) + T a ^ k) ∂P n := by
      refine integral_mono (Q_int a k) ((hD.add (integrable_const _)).const_mul _) fun x => ?_
      exact (split_pow (Q a x) m k).trans (mul_le_mul_of_nonneg_left
        (add_le_add (hx x) (pow_le_pow_left₀ (sq_nonneg _) hm k)) (by positivity))
    _ = _ := by
      unfold D
      rw [integral_const_mul, integral_add hD (integrable_const _), integral_prod _ (diff_int a k)]
      simp

lemma combine (A : ℝ) (hA : 1 ≤ A) (a : Fin n → V n) (k : ℕ) (hk : 1 ≤ k)
    (hM : M k ≤ (A * k)^k) :
    (∫ x, Q a x ^ (2*k) ∂P n) ≤ (32 * A^2)^k * (k : ℝ)^(2*k) * T a ^ k := by
  let B := 4 * T a * (A * k)^2
  have ht := T_nn a
  have hb : T a ≤ B := by
    have h1 : 1 ≤ A * k := one_le_mul_of_one_le_of_one_le hA (by exact_mod_cast hk)
    exact (show T a ≤ 4 * T a by linarith).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1))
  have hD : D a k ≤ B ^ k := by
    refine (D_bound a k hk).trans ?_
    have hd : 0 ≤ D a 1 := integral_nonneg fun z => (even_two_mul 1).pow_nonneg _
    unfold B
    rw [mul_pow, ← pow_mul, mul_comm 2 k, pow_mul]
    exact mul_le_mul (pow_le_pow_left₀ hd (D_one a) _) (pow_le_pow_left₀ (M_nonneg _) hM _)
      (sq_nonneg _) (by positivity)
  have h2 : (2:ℝ) ≤ 2^k := by simpa only [pow_one] using
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk)
  have hB := ht.trans hb
  calc
    _ ≤ 4^k * (D a k + T a ^ k) := symmetrize a k
    _ ≤ 4^k * (B^k + B^k) := mul_le_mul_of_nonneg_left
      (add_le_add hD (pow_le_pow_left₀ ht hb k)) (by positivity)
    _ ≤ 4^k * (2^k * B^k) := by rw [← two_mul]; gcongr
    _ = _ := by
      rw [pow_mul (k:ℝ), ← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow]
      congr 1
      unfold B
      ring

end Chaos

open Chaos

theorem OMA.solution : type_of% @OMA.S_mo_381228_c2.main := by
  obtain ⟨A, hA, hM⟩ := M_bound
  refine ⟨32 * A^2, by positivity, fun n k a => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  simp only [(even_two_mul k).pow_abs, sq_abs]
  exact combine A hA a k hk (hM k hk)

