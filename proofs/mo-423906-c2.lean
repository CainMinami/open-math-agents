import OMAStatements.S_mo_423906_c2

open MeasureTheory ProbabilityTheory Matrix Filter Topology Unitary
open OMA.S_mo_423906_c2
open scoped NNReal ENNReal
noncomputable section
namespace Wishart

variable {n d : ℕ}

private abbrev G := gaussianReal 0 1
private abbrev rowLaw (d : ℕ) := Measure.pi (fun _ : Fin d => G)

local instance lawProb (n d : ℕ) : IsProbabilityMeasure (law n d) := by
  unfold law
  infer_instance

private lemma entry (z : Fin n → Fin d → ℝ) (j k : Fin d) :
    S z j k = ((n : ℝ) * d)⁻¹ * ∑ i, z i j * z i k := by
  simp only [S, X, Matrix.smul_apply, smul_eq_mul, mul_apply, transpose_apply, of_apply,
    div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg _), ← Finset.sum_div]
  simp only [div_eq_mul_inv, _root_.mul_inv_rev]
  ring

private lemma psd (z : Fin n → Fin d → ℝ) : (S z).PosSemidef := by
  unfold S
  apply PosSemidef.smul _ (by positivity)
  simpa using posSemidef_conjTranspose_mul_self (X z)

private lemma tr (z : Fin n → Fin d → ℝ) :
    (S z).trace = ((n : ℝ) * d)⁻¹ * ∑ i, ∑ j, z i j ^ 2 := by
  simp only [trace, diag_apply, entry, ← Finset.mul_sum, sq]
  rw [Finset.sum_comm]

private lemma qtr (z : Fin n → Fin d → ℝ) :
    (S z * S z).trace = ∑ j, ∑ k, (S z j k) ^ 2 := by
  simp only [trace, diag_apply, mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [entry, entry z k j, sq]
  simp_rw [mul_comm (z _ k) (z _ j)]

/- 先在一行上计算二阶矩，四阶矩只需要一个与维数无关的界。 -/
private def C : ℝ := 2 * ∫ x : ℝ, x ^ 4 ∂G

private def pair (j k : Fin d) (r : Fin d → ℝ) := r j * r k

private lemma fourth (j : Fin d) : Integrable (fun r => r j ^ 4) (rowLaw d) := by
  refine integrable_comp_eval (μ := fun _ : Fin d => G) (f := fun x : ℝ => x ^ 4) (i := j) ?_
  have h : MemLp id ((4 : ℕ) : ℝ≥0∞) G :=
    memLp_id_gaussianReal' _ (by norm_num)
  simpa [Real.norm_eq_abs, (show Even (4 : ℕ) from ⟨2, rfl⟩).pow_abs] using
    h.integrable_norm_pow'

private lemma pairBound (j k : Fin d) (r : Fin d → ℝ) :
    (pair j k r) ^ 2 ≤ r j ^ 4 + r k ^ 4 := by
  unfold pair
  nlinarith [sq_nonneg (r j ^ 2 - r k ^ 2), sq_nonneg (r j * r k)]

private lemma pairLp (j k : Fin d) : MemLp (pair j k) 2 (rowLaw d) := by
  rw [memLp_two_iff_integrable_sq (by unfold pair; fun_prop)]
  exact ((fourth j).add (fourth k)).mono_nonneg (by unfold pair; fun_prop)
    (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ (pairBound j k))

private lemma pairVar (j k : Fin d) : variance (pair j k) (rowLaw d) ≤ C := by
  refine (variance_le_expectation_sq (pairLp j k).aestronglyMeasurable).trans ?_
  have eval4 (l : Fin d) : ∫ r, r l ^ 4 ∂rowLaw d = ∫ x : ℝ, x ^ 4 ∂G :=
    integral_comp_eval (μ := fun _ : Fin d => G) (i := l) (f := fun x : ℝ => x ^ 4) (by fun_prop)
  refine (integral_mono (pairLp j k).integrable_sq ((fourth j).add (fourth k))
    (pairBound j k)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (fourth j) (fourth k), eval4, eval4, C, two_mul]

private lemma pairMean (j k : Fin d) :
    ∫ r, pair j k r ∂rowLaw d = if j = k then 1 else 0 := by
  by_cases h : j = k
  · subst k
    simp only [if_true, pair, ← sq]
    rw [integral_comp_eval (μ := fun _ : Fin d => G) (i := j)
      (f := fun x : ℝ => x ^ 2) (by fun_prop)]
    have hh := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (by fun_prop)] at hh
    simpa [G] using hh
  · have hi : iIndepFun (fun (i : Fin d) (r : Fin d → ℝ) => r i) (rowLaw d) :=
      iIndepFun_pi (μ := fun _ : Fin d => G) (X := fun _ => id) (fun _ => aemeasurable_id)
    have hz : ∫ r, r j ∂rowLaw d = 0 :=
      (integral_eval (μ := fun _ : Fin d => G) (i := j)).trans integral_id_gaussianReal
    rw [if_neg h, show pair j k = fun r => r j * r k from rfl,
      (hi.indepFun h).integral_fun_mul_eq_mul_integral
        (measurable_pi_apply j).aestronglyMeasurable (measurable_pi_apply k).aestronglyMeasurable, hz, zero_mul]

private def gram (j k : Fin d) (z : Fin n → Fin d → ℝ) := ∑ i, pair j k (z i)

private lemma gramLp (j k : Fin d) : MemLp (gram j k) 2 (law n d) :=
  memLp_finsetSum Finset.univ (f := fun (i : Fin n) (z : Fin n → Fin d → ℝ) => pair j k (z i))
    (fun i _ => (pairLp j k).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n => rowLaw d) i))

private lemma gramMean (j k : Fin d) :
    ∫ z, gram j k z ∂law n d = n * (if j = k then (1 : ℝ) else 0) := by
  unfold gram
  have hi (i : Fin n) : Integrable (fun z => pair j k (z i)) (law n d) :=
    integrable_comp_eval (μ := fun _ : Fin n => rowLaw d) (i := i)
      ((pairLp j k).integrable (by norm_num))
  rw [integral_finsetSum _ (fun i _ => hi i)]
  have he (i : Fin n) : ∫ z, pair j k (z i) ∂law n d = ∫ r, pair j k r ∂rowLaw d :=
    integral_comp_eval (μ := fun _ : Fin n => rowLaw d) (i := i)
      (pairLp j k).aestronglyMeasurable
  simp [he, pairMean]

private lemma gramSecond (j k : Fin d) :
    ∫ z, gram j k z ^ 2 ∂law n d ≤ n * C + if j = k then (n : ℝ) ^ 2 else 0 := by
  have hv : variance (gram j k) (law n d) = n * variance (pair j k) (rowLaw d) := by
    have he : (gram (n := n) j k) =
        ∑ i : Fin n, fun z : Fin n → Fin d → ℝ => pair j k (z i) := by
      ext z
      simp only [gram, Finset.sum_apply]
    rw [he]
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using!
      (variance_sum_pi (μ := fun _ : Fin n => rowLaw d) (X := fun _ => pair j k)
        (fun _ => pairLp j k))
  rw [variance_eq_sub (gramLp j k), gramMean] at hv
  have h := mul_le_mul_of_nonneg_left (pairVar j k) (Nat.cast_nonneg (α := ℝ) n)
  simp only [Pi.pow_apply] at hv
  split_ifs at hv ⊢ <;> linarith

private lemma sLp (j k : Fin d) : MemLp (fun z => S z j k) 2 (law n d) := by
  simp_rw [entry]
  exact (gramLp j k).const_mul _

private lemma trInt : Integrable (fun z => (S z).trace) (law n d) :=
  integrable_finsetSum _ (f := fun j z => S z j j)
    (fun j _ => (sLp j j).integrable (by norm_num))

private lemma trMean (hn : 0 < n) (hd : 0 < d) :
    ∫ z, (S z).trace ∂law n d = 1 := by
  have he (j : Fin d) : ∫ z, S z j j ∂law n d = ((n : ℝ) * d)⁻¹ * n := by
    simp_rw [entry]
    rw [integral_const_mul]
    change _ * (∫ z, gram j j z ∂law n d) = _
    rw [gramMean, if_pos rfl, mul_one]
  simp only [trace, diag_apply]
  rw [integral_finsetSum _ (fun j _ => (sLp j j).integrable (by norm_num))]
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

private lemma qInt : Integrable (fun z => (S z * S z).trace) (law n d) := by
  simp_rw [qtr]
  exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
    (sLp j k).integrable_sq

private lemma qMean (hn : 0 < n) (hd : 0 < d) :
    ∫ z, (S z * S z).trace ∂law n d ≤ C / n + 1 / d := by
  have he (j k : Fin d) : ∫ z, (S z j k) ^ 2 ∂law n d ≤
      (((n : ℝ) * d)⁻¹) ^ 2 * (n * C + if j = k then (n : ℝ) ^ 2 else 0) := by
    simp_rw [entry, mul_pow]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (gramSecond j k) (sq_nonneg _)
  simp_rw [qtr]
  have hi (j : Fin d) : Integrable (fun z => ∑ k, S z j k ^ 2) (law n d) :=
    integrable_finsetSum _ fun k _ => (sLp j k).integrable_sq
  rw [integral_finsetSum _ (fun j _ => hi j)]
  refine le_trans (b := ∑ j : Fin d, ∑ k : Fin d,
    (((n : ℝ) * d)⁻¹) ^ 2 * (n * C + if j = k then (n : ℝ) ^ 2 else 0)) ?_ ?_
  · apply Finset.sum_le_sum
    intro j _
    rw [integral_finsetSum _ (fun k _ => (sLp j k).integrable_sq)]
    exact Finset.sum_le_sum fun k _ => he j k
  · simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    apply le_of_eq
    field_simp


/- 在 1/4 处使用高斯积分，再用凸性处理较小的参数。 -/
private def K : ℝ := ∫ x : ℝ, Real.exp (x ^ 2 / 4) ∂G

private lemma gaussInt : Integrable (fun x : ℝ => Real.exp (x ^ 2 / 4)) G := by
  have hp : 0 < K := by
    unfold K G
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul, mul_assoc,
      ← Real.exp_add]
    have he (x : ℝ) : -x ^ 2 / 2 + x ^ 2 / 4 = -(1/4 : ℝ) * x ^ 2 := by ring
    simp_rw [he]
    rw [integral_const_mul, integral_gaussian]
    positivity
  by_contra h
  exact hp.ne' (integral_undef h)

private lemma smallExp (t : ℝ) (ht : 0 ≤ t) (ht' : 4 * t ≤ 1) :
    Integrable (fun x : ℝ => Real.exp (t * x ^ 2)) G ∧
    (∫ x : ℝ, Real.exp (t * x ^ 2) ∂G) ≤ Real.exp (4 * t * K) := by
  have h (x : ℝ) : Real.exp (t * x ^ 2) ≤ 1 + 4 * t * Real.exp (x ^ 2 / 4) := by
    have hh := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (x ^ 2 / 4))
      (sub_nonneg.mpr ht') (show 0 ≤ 4 * t by positivity) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one,
      show 4 * t * (x ^ 2 / 4) = t * x ^ 2 by ring] at hh
    linarith
  have hu := (integrable_const (μ := G) (1 : ℝ)).add (gaussInt.const_mul (4 * t))
  have hi : Integrable (fun x : ℝ => Real.exp (t * x ^ 2)) G :=
    hu.mono_nonneg (by fun_prop) (ae_of_all _ fun _ => (Real.exp_pos _).le) (ae_of_all _ h)
  refine ⟨hi, (integral_mono hi hu h).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) (gaussInt.const_mul _), integral_const_mul,
    integral_const, probReal_univ, one_smul, add_comm]
  exact Real.add_one_le_exp _

private def B := Real.exp (16 * K)

private lemma expMean (hn : 16 ≤ n) (hd : 1 ≤ d) :
    Integrable (fun z => Real.exp (4 * (S z).trace)) (law n d) ∧
    (∫ z, Real.exp (4 * (S z).trace) ∂law n d) ≤ B := by
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < (n : ℝ) * d := by positivity
  let t := 4 * ((n : ℝ) * d)⁻¹
  have ht : 4 * t ≤ 1 := by
    unfold t
    rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ hp]
    nlinarith
  obtain ⟨hi, hb⟩ := smallExp t (by unfold t; positivity) ht
  let f := fun x : ℝ => Real.exp (t * x ^ 2)
  let g := fun r : Fin d → ℝ => ∏ j, f (r j)
  have hg : Integrable g (rowLaw d) :=
    Integrable.fintype_prod (f := fun _ : Fin d => f) (μ := fun _ => G) (fun _ => hi)
  have he (z : Fin n → Fin d → ℝ) :
      Real.exp (4 * (S z).trace) = ∏ i, g (z i) := by
    rw [tr, ← mul_assoc]
    simp only [Finset.mul_sum, Real.exp_sum, g, f, t]
  simp_rw [he]
  refine ⟨Integrable.fintype_prod (f := fun _ : Fin n => g)
    (μ := fun _ => rowLaw d) (fun _ => hg), ?_⟩
  change (∫ z : Fin n → Fin d → ℝ, ∏ i, g (z i) ∂Measure.pi (fun _ => rowLaw d)) ≤ _
  rw [integral_fintype_prod_eq_pow g, Fintype.card_fin]
  unfold g rowLaw
  rw [integral_fintype_prod_eq_pow f, Fintype.card_fin, ← pow_mul]
  have hf : 0 ≤ ∫ x, f x ∂G := integral_nonneg fun x => (Real.exp_pos _).le
  refine (pow_le_pow_left₀ hf hb (d * n)).trans ?_
  rw [← Real.exp_nat_mul, B]
  apply le_of_eq
  congr 1
  unfold t
  push_cast
  have hn0 : 0 < (n : ℝ) := by linarith
  have hd0 : 0 < (d : ℝ) := by linarith
  field_simp

  ring

/- 谱分解同时给出四个迹的表达式。 -/
private lemma spectral (z : Fin n → Fin d → ℝ) :
    ∃ v : Fin d → ℝ, (∀ j, 0 ≤ v j) ∧
      (S z).trace = ∑ j, v j ∧
      (S z * S z).trace = ∑ j, v j ^ 2 ∧
      (T z).trace = ∑ j, Real.exp (v j) ∧
      (T z * S z).trace = ∑ j, Real.exp (v j) * v j := by
  let v := (psd z).1.eigenvalues
  let U := (psd z).1.eigenvectorUnitary
  let F := conjStarAlgAut ℝ _ U
  have hs : S z = F (diagonal v) := (psd z).1.spectral_theorem
  have ht : T z = F (diagonal fun j => Real.exp (v j)) := by
    unfold T
    rw [hs]
    have hc (A : Matrix (Fin d) (Fin d) ℝ) :
        NormedSpace.exp (F A) = F (NormedSpace.exp A) :=
      Matrix.exp_units_conj (Unitary.toUnits U) A
    rw [hc, Matrix.exp_diagonal, Pi.exp_def, Real.exp_eq_exp_ℝ]
  have htr (A : Matrix (Fin d) (Fin d) ℝ) : (F A).trace = A.trace := by
    unfold F
    rw [conjStarAlgAut_apply, trace_mul_cycle, coe_star_mul_self, one_mul]
  refine ⟨v, (psd z).eigenvalues_nonneg, ?_⟩
  rw [ht, hs, ← map_mul, ← map_mul, htr, htr, htr, htr]
  simp only [diagonal_mul_diagonal, trace_diagonal, sq, and_self]

private lemma contS : Continuous (S (n := n) (d := d)) := by
  apply continuous_matrix
  intro i j
  simp_rw [entry]
  fun_prop

open scoped Matrix.Norms.Operator in
private lemma contT : Continuous (T (n := n) (d := d)) :=
  NormedSpace.exp_continuous.comp contS

private lemma scalar (x t : ℝ) (hx : 0 ≤ x) (hxt : x ≤ t) :
    1 + x ≤ Real.exp x ∧ Real.exp x ≤ 1 + Real.exp x * x ∧
    Real.exp x * x ≤ x + x ^ 2 * Real.exp t := by
  have h1 := Real.add_one_le_exp x
  have h2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  have h3 : Real.exp x ≤ 1 + Real.exp x * x := by linarith
  refine ⟨by linarith, h3, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_right h3 hx,
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxt) (sq_nonneg x)]

private lemma splitExp (t q M : ℝ) (ht : 0 ≤ t) (hq : 0 ≤ q)
    (hqt : q ≤ t ^ 2) (hm : 0 < M) :
    q * Real.exp t ≤ M * q + Real.exp (4 * t) / M := by
  rcases le_total (Real.exp t) M with h | h
  · exact (mul_le_mul_of_nonneg_left h hq).trans (by
      rw [mul_comm q M]; exact le_add_of_nonneg_right (by positivity))
  have hq' : q ≤ (Real.exp t) ^ 2 :=
    hqt.trans (pow_le_pow_left₀ ht (by linarith [Real.add_one_le_exp t]) _)
  apply le_add_of_nonneg_of_le (by positivity)
  rw [le_div_iff₀ hm]
  calc
    _ ≤ (Real.exp t) ^ 2 * Real.exp t * Real.exp t := by gcongr
    _ = Real.exp (4 * t) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      ring_nf


/- 两个量共用同一误差上界。先固定 M，最后令 M 任意大。 -/
private lemma bounds (z : Fin n → Fin d → ℝ) (M : ℝ) (hm : 0 < M) :
    0 ≤ (S z).trace ∧
    d + (S z).trace ≤ (T z).trace ∧
    (T z).trace ≤ d + (T z * S z).trace ∧
    (T z * S z).trace ≤ (S z).trace + M * (S z * S z).trace +
      Real.exp (4 * (S z).trace) / M := by
  obtain ⟨v, hn, ht, hq, he, hp⟩ := spectral z
  rw [ht, hq, he, hp]
  have ht0 : 0 ≤ ∑ j, v j := Finset.sum_nonneg fun j _ => hn j
  have hl (j : Fin d) : v j ≤ ∑ k, v k :=
    Finset.single_le_sum (f := v) (fun k _ => hn k) (Finset.mem_univ j)
  have hs (j : Fin d) := scalar _ _ (hn j) (hl j)
  refine ⟨ht0, ?_, ?_, ?_⟩
  · simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] using
      (Finset.sum_le_sum (s := Finset.univ) fun j _ => (hs j).1)
  · simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] using
      (Finset.sum_le_sum (s := Finset.univ) fun j _ => (hs j).2.1)
  · have h := Finset.sum_le_sum (s := Finset.univ) fun j _ => (hs j).2.2
    rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h
    have ha := splitExp _ (∑ j, v j ^ 2) M ht0 (Finset.sum_nonneg fun j _ => sq_nonneg _)
      (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => hn i) hm
    exact h.trans (by rw [add_assoc]; exact add_le_add_right ha _)

private lemma meanBounds (hn : 16 ≤ n) (hd : 1 ≤ d) (M : ℝ) (hm : 0 < M) :
    1 ≤ meanT n d - d ∧ meanT n d - d ≤ meanTS n d ∧
    meanTS n d ≤ 1 + M * (C / n + 1 / d) + B / M := by
  have hn0 : 0 < n := by omega
  have h (z : Fin n → Fin d → ℝ) := bounds z M hm
  let u (z : Fin n → Fin d → ℝ) := (S z).trace + M * (S z * S z).trace +
    Real.exp (4 * (S z).trace) / M
  obtain ⟨hei, heb⟩ := expMean hn hd
  have hq := (qInt (n := n) (d := d)).const_mul M
  have hu : Integrable u (law n d) := (trInt.add hq).add (hei.div_const M)
  have hc := integrable_const (μ := law n d) (d : ℝ)
  have hts : Integrable (fun z => (T z * S z).trace) (law n d) := by
    refine hu.mono_nonneg (contT.mul contS).matrix_trace.aestronglyMeasurable
      (ae_of_all _ fun z => ?_) (ae_of_all _ fun z => (h z).2.2.2)
    linarith only [(h z).1, (h z).2.1, (h z).2.2.1]
  have ht : Integrable (fun z => (T z).trace) (law n d) :=
    (hc.add hts).mono_nonneg contT.matrix_trace.aestronglyMeasurable
      (ae_of_all _ fun z => (add_nonneg (Nat.cast_nonneg d) (h z).1).trans (h z).2.1)
      (ae_of_all _ fun z => (h z).2.2.1)
  unfold meanT meanTS
  refine ⟨?_, ?_, (integral_mono hts hu (fun z => (h z).2.2.2)).trans ?_⟩
  · have h1 := integral_mono (hc.add trInt) ht (fun z => (h z).2.1)
    simp only [Pi.add_apply] at h1
    rw [integral_add hc trInt, trMean hn0 hd, integral_const, probReal_univ, one_smul] at h1
    linarith
  · have h2 := integral_mono ht (hc.add hts) (fun z => (h z).2.2.1)
    simp only [Pi.add_apply] at h2
    rw [integral_add hc hts, integral_const, probReal_univ, one_smul] at h2
    linarith
  · unfold u
    have hsum : Integrable (fun z => (S z).trace + M * (S z * S z).trace) (law n d) :=
      trInt.add hq
    rw [integral_add hsum (hei.div_const M)]
    rw [integral_add trInt hq, trMean hn0 hd, integral_const_mul, integral_div]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (qMean hn0 hd) hm.le))
      (div_le_div_of_nonneg_right heb hm.le)


private lemma bothLimits (n d : ℕ → ℕ)
    (hn : Tendsto n atTop atTop) (hd : Tendsto d atTop atTop) :
    Tendsto (fun k => meanT (n k) (d k)) atTop atTop ∧
    Tendsto (fun k => meanT (n k) (d k) - d k) atTop (𝓝 1) ∧
    Tendsto (fun k => meanTS (n k) (d k)) atTop (𝓝 1) := by
  have ha : ∀ᶠ k in atTop, 16 ≤ n k := hn.eventually (eventually_ge_atTop 16)
  have hb : ∀ᶠ k in atTop, 1 ≤ d k := hd.eventually (eventually_ge_atTop 1)
  have hl : ∀ᶠ k in atTop, 1 ≤ meanT (n k) (d k) - d k ∧
      meanT (n k) (d k) - d k ≤ meanTS (n k) (d k) := by
    filter_upwards [ha, hb] with k hk hk'
    have h := meanBounds hk hk' 1 one_pos
    exact ⟨h.1, h.2.1⟩
  have hts : Tendsto (fun k => meanTS (n k) (d k)) atTop (𝓝 1) := by
    refine tendsto_order.2 ⟨fun a h => ?_, fun b h => ?_⟩
    · filter_upwards [hl] with k hk using h.trans_le (hk.1.trans hk.2)
    obtain ⟨m, hm, hmb⟩ := ((eventually_gt_atTop (0 : ℕ)).and
      ((tendsto_const_div_atTop_nhds_zero_nat B).eventually
        (gt_mem_nhds (sub_pos.mpr h)))).exists
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hlim : Tendsto (fun k => 1 + (m : ℝ) * (C / n k + 1 / d k) + B / m)
        atTop (𝓝 (1 + B / m)) := by
      have hz := ((tendsto_const_div_atTop_nhds_zero_nat C).comp hn).add
        ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hd)
      simpa only [Function.comp_def, add_zero, mul_zero] using
        ((hz.const_mul (m : ℝ)).const_add 1).add_const (B / m)
    have hlt : 1 + B / (m : ℝ) < b := by
      change B / (m : ℝ) < b - 1 at hmb
      linarith
    filter_upwards [ha, hb, hlim.eventually (gt_mem_nhds hlt)] with k hk hk' hk''
    exact (meanBounds hk hk' m hm').2.2.trans_lt hk''
  refine ⟨?_, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hts
    (hl.mono fun _ h => h.1) (hl.mono fun _ h => h.2), hts⟩
  have hdt : Tendsto (fun k => (d k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hd
  refine tendsto_atTop_mono' _ ?_ hdt
  filter_upwards [hl] with k hk
  linarith [hk.1]

end Wishart

theorem OMA.solution : type_of% @OMA.S_mo_423906_c2.main := by
  intro n d _γ _hγ hn hd _hratio
  exact Wishart.bothLimits n d hn hd

