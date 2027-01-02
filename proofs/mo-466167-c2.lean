import OMAStatements.S_mo_466167_c2
import Mathlib

namespace P466167
open OMA.S_mo_466167_c2 MeasureTheory ProbabilityTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d J : ℕ}

section det
variable (D : EuclideanSpace ℝ ι →ₗ[ℝ] (ι → EuclideanSpace ℝ (Fin d)))
  {g₁ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ}

lemma drift_inner (x y : EuclideanSpace ℝ ι) :
    inner ℝ (drift D g₁ t x) y = -∑ i, g₁ t (D x i) * inner ℝ (D x i) (D y i) := by
  have hy : y = ∑ l, y l • EuclideanSpace.single l (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  have hD : ∀ i, D y i = ∑ l, y l • D (EuclideanSpace.single l 1) i := by
    intro i; conv_lhs => rw [hy]
    simp [map_sum, Finset.sum_apply]
  simp only [drift, PiLp.inner_apply, hD, inner_sum, inner_smul_left, inner_smul_right,
    RCLike.inner_apply, Finset.mul_sum]
  simp only [conj_trivial, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring

variable {D} {M L : ℝ}

lemma drift_sq (hM : ∀ z, |g₁ t z| ≤ M) (hL : ∀ y, ∑ i, ‖D y i‖ ^ 2 ≤ L * ‖y‖ ^ 2)
    (x : EuclideanSpace ℝ ι) :
    ‖drift D g₁ t x‖ ^ 2 ≤ M ^ 2 * L * ∑ i, ‖D x i‖ ^ 2 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set S := ∑ i, ‖D x i‖ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => by positivity
  have hLS : 0 ≤ L * S := by
    rcases le_total 0 L with h | h
    · positivity
    · have h1 := hL x
      have : S ≤ 0 := h1.trans (mul_nonpos_of_nonpos_of_nonneg h (by positivity))
      rw [le_antisymm this hS0, mul_zero]
  set b := drift D g₁ t x with hb
  have h1 : ‖b‖ ^ 2 ≤ M * ∑ i, ‖D x i‖ * ‖D b i‖ := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [hb, drift_inner]
    rw [← hb, ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_
    rw [abs_neg, abs_mul]
    exact mul_le_mul (hM _) (abs_real_inner_le_norm _ _) (abs_nonneg _) hM0
  have h2 : (∑ i, ‖D x i‖ * ‖D b i‖) ^ 2 ≤ S * (L * ‖b‖ ^ 2) :=
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_left (hL b) hS0)
  have h3 : (‖b‖ ^ 2) ^ 2 ≤ M ^ 2 * (S * (L * ‖b‖ ^ 2)) := by
    refine (pow_le_pow_left₀ (by positivity) h1 2).trans ?_
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
  rcases (sq_nonneg ‖b‖).eq_or_lt with h0 | h0
  · rw [← h0, mul_assoc]; positivity
  · refine le_of_mul_le_mul_right ?_ h0
    calc ‖b‖ ^ 2 * ‖b‖ ^ 2 = (‖b‖ ^ 2) ^ 2 := by ring
      _ ≤ _ := h3
      _ = _ := by ring

lemma exists_L (D : EuclideanSpace ℝ ι →ₗ[ℝ] (ι → EuclideanSpace ℝ (Fin d))) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ y, ∑ i, ‖D y i‖ ^ 2 ≤ L * ‖y‖ ^ 2 := by
  let D' := LinearMap.toContinuousLinearMap D
  refine ⟨Fintype.card ι * ‖D'‖ ^ 2, by positivity, fun y => ?_⟩
  have : ∀ i ∈ Finset.univ, ‖D y i‖ ^ 2 ≤ ‖D'‖ ^ 2 * ‖y‖ ^ 2 := fun i _ => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm (D y) i).trans (D'.le_opNorm y)) 2
  refine (Finset.sum_le_sum this).trans ?_
  simp [mul_assoc]

omit [DecidableEq ι] in
lemma D_meas (D : EuclideanSpace ℝ ι →ₗ[ℝ] (ι → EuclideanSpace ℝ (Fin d))) (i : ι) :
    Measurable fun x => D x i :=
  ((continuous_apply i).comp (LinearMap.continuous_of_finiteDimensional D)).measurable

lemma drift_meas (hg : Measurable (g₁ t)) : Measurable (drift D g₁ t) := by
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_lambda _ fun l => ?_)
  refine (Finset.measurable_sum _ fun i _ => ?_).neg
  exact ((hg.comp (D_meas D i)).smul (D_meas D i)).inner measurable_const

lemma noise_meas {Ω : Type} {m : MeasurableSpace Ω}
    (D : EuclideanSpace ℝ ι →ₗ[ℝ] (ι → EuclideanSpace ℝ (Fin d)))
    {x : Ω → EuclideanSpace ℝ ι} (hx : Measurable x) {η : Ω → Fin J → ℝ} (hη : Measurable η)
    {g₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ} (hg : Measurable (g₂ t)) (c : Fin J → ℝ)
    (e : Fin J → EuclideanSpace ℝ ι) :
    Measurable fun ω => sig D g₂ t (x ω) (∑ j, (c j * η ω j) • e j) := by
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_lambda _ fun i => ?_)
  refine ((hg.comp (D_meas D i)).comp hx).mul ?_
  have hn : Measurable fun ω => ∑ j, c j * η ω j * e j i :=
    Finset.measurable_sum _ fun j _ =>
      (((measurable_pi_apply j).comp hη).const_mul _).mul_const _
  convert hn using 2 with ω
  simp [Finset.sum_apply]

end det

section step
variable {Ω : Type} {m m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

lemma step (hm : m ≤ m0) {x : Ω → EuclideanSpace ℝ ι} (hx : Measurable[m] x)
    (hx2 : Integrable (fun ω => ‖x ω‖ ^ 2) P) {η : Ω → Fin J → ℝ} (hη : Measurable η)
    (hi : Indep m (MeasurableSpace.comap η inferInstance) P)
    (h2 : ∀ j, MemLp (fun ω => η ω j) 2 P ∧ ∫ ω, η ω j ∂P = 0)
    (hc : ∀ i j, ∫ ω, η ω i * η ω j ∂P = if i = j then 1 else 0)
    {y : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hy : Measurable y)
    {s : ι → EuclideanSpace ℝ ι → ℝ} (hs : ∀ i, Measurable (s i)) {C1 C2 : ℝ}
    (hyb : ∀ z, ‖y z‖ ^ 2 ≤ C1 * ‖z‖ ^ 2 + C2) (hsb : ∀ i z, s i z ^ 2 ≤ C1 * ‖z‖ ^ 2 + C2)
    (c : Fin J → ℝ) (e : Fin J → EuclideanSpace ℝ ι) {x' : Ω → EuclideanSpace ℝ ι}
    (hx' : ∀ ω i, x' ω i = y (x ω) i + s i (x ω) * ∑ j, c j * η ω j * e j i) :
    Integrable (fun ω => ‖x' ω‖ ^ 2) P ∧
    ∫ ω, ‖x' ω‖ ^ 2 ∂P = ∫ ω, ‖y (x ω)‖ ^ 2 ∂P +
      ∑ i, ∑ j, c j ^ 2 * e j i ^ 2 * ∫ ω, s i (x ω) ^ 2 ∂P := by
  have hx0 : Measurable x := hx.mono hm le_rfl
  have ind : ∀ (φ : EuclideanSpace ℝ ι → ℝ) (ψ : (Fin J → ℝ) → ℝ), Measurable φ → Measurable ψ →
      IndepFun (fun ω => φ (x ω)) (fun ω => ψ (η ω)) P := by
    intro φ ψ hφ hψ
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right hi ?_) ?_
    · exact (hψ.comp (comap_measurable η)).comap_le
    · exact (hφ.comp hx).comap_le
  have bd : Integrable (fun ω => C1 * ‖x ω‖ ^ 2 + C2) P := (hx2.const_mul _).add (integrable_const _)
  have iy : Integrable (fun ω => ‖y (x ω)‖ ^ 2) P :=
    bd.mono' ((hy.comp hx0).norm.pow_const 2).aestronglyMeasurable
      (.of_forall fun ω => by rw [Real.norm_of_nonneg (by positivity)]; exact hyb _)
  have is : ∀ i, Integrable (fun ω => s i (x ω) ^ 2) P := fun i =>
    bd.mono' (((hs i).comp hx0).pow_const 2).aestronglyMeasurable
      (.of_forall fun ω => by rw [Real.norm_of_nonneg (by positivity)]; exact hsb _ _)
  have hyi : ∀ i, Measurable fun z => y z i := fun i =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable).comp hy
  have iys : ∀ i, Integrable (fun ω => y (x ω) i * s i (x ω)) P := fun i => by
    refine (iy.add (is i)).mono' (((hyi i).mul (hs i)).comp hx0).aestronglyMeasurable
      (.of_forall fun ω => ?_)
    have h1 : (y (x ω) i) ^ 2 ≤ ‖y (x ω)‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.single_le_sum (f := fun i => (y (x ω) i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [Real.norm_eq_abs, abs_le]
    simp only [Pi.add_apply]
    constructor <;> nlinarith [sq_nonneg (y (x ω) i + s i (x ω)), sq_nonneg (y (x ω) i - s i (x ω))]
  have iη : ∀ j, Integrable (fun ω => η ω j) P := fun j => (h2 j).1.integrable (by norm_num)
  have iηη : ∀ j l, Integrable (fun ω => η ω j * η ω l) P := fun j l => (h2 j).1.integrable_mul (h2 l).1
  have f1 : ∀ i j, Integrable (fun ω => (y (x ω) i * s i (x ω)) * η ω j) P ∧
      ∫ ω, (y (x ω) i * s i (x ω)) * η ω j ∂P = 0 := fun i j => by
    have I := ind (fun z => y z i * s i z) (fun v => v j) ((hyi i).mul (hs i)) (measurable_pi_apply j)
    refine ⟨I.integrable_mul (iys i) (iη j), ?_⟩
    rw [I.integral_fun_mul_eq_mul_integral (iys i).1 (iη j).1, (h2 j).2, mul_zero]
  have f2 : ∀ i j l, Integrable (fun ω => s i (x ω) ^ 2 * (η ω j * η ω l)) P ∧
      ∫ ω, s i (x ω) ^ 2 * (η ω j * η ω l) ∂P = (∫ ω, s i (x ω) ^ 2 ∂P) * if j = l then 1 else 0 := fun i j l => by
    have I := ind (fun z => s i z ^ 2) (fun v => v j * v l) ((hs i).pow_const 2)
      ((measurable_pi_apply j).mul (measurable_pi_apply l))
    refine ⟨I.integrable_mul (is i) (iηη j l), ?_⟩
    rw [I.integral_fun_mul_eq_mul_integral (is i).1 (iηη j l).1, hc]
  have ex : (fun ω => ‖x' ω‖ ^ 2) = fun ω => ‖y (x ω)‖ ^ 2 +
      (∑ i, ∑ j, 2 * c j * e j i * ((y (x ω) i * s i (x ω)) * η ω j) +
      ∑ i, ∑ j, ∑ l, c j * e j i * (c l * e l i) * (s i (x ω) ^ 2 * (η ω j * η ω l))) := by
    funext ω
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have a1 : ∑ j, 2 * c j * e j i * ((y (x ω) i * s i (x ω)) * η ω j) =
        2 * y (x ω) i * (s i (x ω) * ∑ j, c j * η ω j * e j i) := by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    have a2 : ∑ j, ∑ l, c j * e j i * (c l * e l i) * (s i (x ω) ^ 2 * (η ω j * η ω l)) =
        (s i (x ω) * ∑ j, c j * η ω j * e j i) ^ 2 := by
      rw [mul_pow, pow_two (∑ j, c j * η ω j * e j i), Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    rw [hx', a1, a2]; ring
  have i1 : Integrable (fun ω => ∑ i, ∑ j, 2 * c j * e j i * ((y (x ω) i * s i (x ω)) * η ω j)) P :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (f1 i j).1.const_mul _
  have i2 : Integrable (fun ω => ∑ i, ∑ j, ∑ l,
      c j * e j i * (c l * e l i) * (s i (x ω) ^ 2 * (η ω j * η ω l))) P :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun l _ => (f2 i j l).1.const_mul _
  rw [ex]
  refine ⟨iy.add (i1.add i2), ?_⟩
  refine (integral_add iy (i1.add i2)).trans ((congrArg (_ + ·) (integral_add i1 i2)).trans ?_)
  dsimp only
  congr 1
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (f1 i j).1.const_mul _,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun l _ => (f2 i j l).1.const_mul _, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (f1 i j).1.const_mul _,
    integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => (f2 i j l).1.const_mul _,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, (f1 i j).2, integral_finsetSum _ fun l _ => (f2 i j l).1.const_mul _]
  simp only [integral_const_mul, (f2 i j _).2]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, zero_add]
  ring

end step

end P466167

open P466167 OMA.S_mo_466167_c2 MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_466167_c2.main := by
  intro Ω m0 P _ ι _ _ d J D g₁ g₂ q e h ν M A B K L ℱ ξ X hh hν hA hB hq hg hb hX0 hX02 hξ h2 hc hrec
  have hM : ∀ t z, |g₁ t z| ≤ M := fun t z =>
    abs_le.2 ⟨by linarith [(hb t z).1, (hb t z).2.1], (hb t z).2.1⟩
  have hs : ∀ t i, Measurable fun x => g₂ t (D x i) := fun t i => (hg t).2.comp (D_meas D i)
  have hdm : ∀ t, Measurable (drift D g₁ t) := fun t => drift_meas (hg t).1
  have hmeas : ∀ k, Measurable[ℱ k] (X k) := by
    intro k
    induction k with
    | zero => exact hX0
    | succ k ih =>
      have ih' : Measurable[ℱ (k + 1)] (X k) := ih.mono (ℱ.mono (Nat.le_succ k)) le_rfl
      have hN := noise_meas D ih' (hξ k).1 (hg (k * h)).2 (fun j => √(h * q j)) e
      rw [funext (hrec k)]
      exact (ih'.add (((hdm _).comp ih').const_smul h)).add hN
  obtain ⟨L0, hL0, hL0'⟩ := exists_L D
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0)
  have hS : ∀ k, Integrable (fun ω => ‖X k ω‖ ^ 2) P →
      Integrable (fun ω => ‖X (k + 1) ω‖ ^ 2) P ∧
      ∫ ω, ‖X (k + 1) ω‖ ^ 2 ∂P = (∫ ω, ‖X k ω + h • drift D g₁ (k * h) (X k ω)‖ ^ 2 ∂P) +
        ∑ i, ∑ j, √(h * q j) ^ 2 * e j i ^ 2 * ∫ ω, g₂ (k * h) (D (X k ω) i) ^ 2 ∂P := by
    intro k hk
    refine step (m := ℱ k) (ℱ.le k) (hmeas k) hk ((hξ k).1.mono (ℱ.le _) le_rfl) (hξ k).2 (h2 k) (hc k)
      (y := fun z => z + h • drift D g₁ (k * h) z) (measurable_id.add ((hdm _).const_smul h))
      (s := fun i z => g₂ (k * h) (D z i)) (hs _)
      (C1 := 2 + 2 * h ^ 2 * (M ^ 2 * L0 * L0) + B * L0) (C2 := A) (fun z => ?_) (fun i z => ?_)
      (fun j => √(h * q j)) e (fun ω i => ?_)
    · have h1 := drift_sq (hM (k * h)) hL0' z
      have h3 : M ^ 2 * L0 * ∑ i, ‖D z i‖ ^ 2 ≤ M ^ 2 * L0 * (L0 * ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hL0' z) (by positivity)
      have h4 : ‖z + h • drift D g₁ (k * h) z‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * (h ^ 2 * ‖drift D g₁ (k * h) z‖ ^ 2) := by
        have := norm_add_le z (h • drift D g₁ (k * h) z)
        rw [norm_smul, Real.norm_of_nonneg hh.le] at this
        have h5 := pow_le_pow_left₀ (norm_nonneg _) this 2
        nlinarith [sq_nonneg (‖z‖ - h * ‖drift D g₁ (k * h) z‖)]
      have h6 := mul_le_mul_of_nonneg_left (h1.trans h3) (sq_nonneg h)
      have h7 : 0 ≤ B * L0 * ‖z‖ ^ 2 := by positivity
      linarith
    · have h1 := (hb (k * h) (D z i)).2.2
      have h3 : ‖D z i‖ ^ 2 ≤ L0 * ‖z‖ ^ 2 :=
        (Finset.single_le_sum (f := fun i => ‖D z i‖ ^ 2) (fun _ _ => by positivity)
          (Finset.mem_univ i)).trans (hL0' z)
      have h4 := mul_le_mul_of_nonneg_left h3 hB
      have h5 : 0 ≤ (2 + 2 * h ^ 2 * (M ^ 2 * L0 * L0)) * ‖z‖ ^ 2 := by positivity
      linarith
    · rw [hrec]; simp [sig, Finset.sum_apply]
  have hint : ∀ k, Integrable (fun ω => ‖X k ω‖ ^ 2) P := by
    intro k; induction k with
    | zero => exact hX02
    | succ k ih => exact (hS k ih).1
  have hg2 : ∀ (k : ℕ) (i : ι), Integrable (fun ω => g₂ (k * h) (D (X k ω) i) ^ 2) P := fun k i => by
    refine (((hint k).const_mul (B * L0)).add (integrable_const A)).mono'
      (((hs _ i).comp ((hmeas k).mono (ℱ.le k) le_rfl)).pow_const 2).aestronglyMeasurable
      (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h3 : ‖D (X k ω) i‖ ^ 2 ≤ L0 * ‖X k ω‖ ^ 2 :=
      (Finset.single_le_sum (f := fun i => ‖D (X k ω) i‖ ^ 2) (fun _ _ => by positivity)
        (Finset.mem_univ i)).trans (hL0' _)
    have := mul_le_mul_of_nonneg_left h3 hB
    have h1 := (hb (k * h) (D (X k ω) i)).2.2
    simp only [Pi.add_apply]; linarith
  refine ⟨fun k => ⟨hint k, ?_⟩, fun hK hL hcfl k => ?_⟩
  · rw [(hS k (hint k)).2]
    congr 1
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : ∀ ω, ‖sig D g₂ (k * h) (X k ω) (e j)‖ ^ 2 = ∑ i, e j i ^ 2 * g₂ (k * h) (D (X k ω) i) ^ 2 := by
      intro ω; rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ => by simp only [sig]; ring
    simp only [this]
    rw [integral_finsetSum _ fun i _ => (hg2 k i).const_mul _, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, Real.sq_sqrt (mul_nonneg hh.le (hq j))]; ring
  · induction k with
    | zero => simp
    | succ k ih =>
      have key : ∫ ω, ‖X (k + 1) ω‖ ^ 2 ∂P ≤ ∫ ω, (‖X k ω‖ ^ 2 + h * K * A * Fintype.card ι) ∂P := by
        have iY : Integrable (fun ω => ‖X k ω + h • drift D g₁ (k * h) (X k ω)‖ ^ 2) P := by
          have hm := (hmeas k).mono (ℱ.le k) le_rfl
          refine ((hint k).const_mul (2 + 2 * h ^ 2 * (M ^ 2 * L0 * L0))).mono'
            ((hm.add (((hdm _).comp hm).const_smul h)).norm.pow_const 2).aestronglyMeasurable
            (.of_forall fun ω => ?_)
          rw [Real.norm_of_nonneg (by positivity)]
          set z := X k ω
          have h1 := drift_sq (hM (k * h)) hL0' z
          have h3 : M ^ 2 * L0 * ∑ i, ‖D z i‖ ^ 2 ≤ M ^ 2 * L0 * (L0 * ‖z‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hL0' z) (by positivity)
          have := norm_add_le z (h • drift D g₁ (k * h) z)
          rw [norm_smul, Real.norm_of_nonneg hh.le] at this
          have h5 := pow_le_pow_left₀ (norm_nonneg _) this 2
          have h6 := mul_le_mul_of_nonneg_left (h1.trans h3) (sq_nonneg h)
          nlinarith [sq_nonneg (‖z‖ - h * ‖drift D g₁ (k * h) z‖)]
        have iZ : Integrable (fun ω => ∑ i, ∑ j, √(h * q j) ^ 2 * e j i ^ 2 *
            g₂ (k * h) (D (X k ω) i) ^ 2) P :=
          integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hg2 k i).const_mul _
        have eZ : ∑ i, ∑ j, √(h * q j) ^ 2 * e j i ^ 2 * ∫ ω, g₂ (k * h) (D (X k ω) i) ^ 2 ∂P =
            ∫ ω, ∑ i, ∑ j, √(h * q j) ^ 2 * e j i ^ 2 * g₂ (k * h) (D (X k ω) i) ^ 2 ∂P := by
          rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hg2 k i).const_mul _]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_finsetSum _ fun j _ => (hg2 k i).const_mul _]
          simp only [integral_const_mul]
        rw [(hS k (hint k)).2, eZ, ← integral_add iY iZ]
        refine integral_mono (iY.add iZ) ((hint k).add (integrable_const _)) fun ω => ?_
        simp only
        set z := X k ω
        set S := ∑ i, ‖D z i‖ ^ 2 with hSdef
        have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => by positivity
        have a1 : ‖z + h • drift D g₁ (k * h) z‖ ^ 2 =
            ‖z‖ ^ 2 + 2 * h * inner ℝ (drift D g₁ (k * h) z) z + h ^ 2 * ‖drift D g₁ (k * h) z‖ ^ 2 := by
          have hco := real_inner_comm z (drift D g₁ (k * h) z)
          rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_of_nonneg hh.le]
          linear_combination (-(2 * h)) * hco
        have a2 : inner ℝ (drift D g₁ (k * h) z) z ≤ -(ν * S) := by
          rw [drift_inner, hSdef, Finset.mul_sum]
          refine neg_le_neg (Finset.sum_le_sum fun i _ => ?_)
          rw [real_inner_self_eq_norm_sq]
          exact mul_le_mul_of_nonneg_right (hb _ _).1 (by positivity)
        have a3 := drift_sq (hM (k * h)) hL z
        have a4 : ∑ i, ∑ j, √(h * q j) ^ 2 * e j i ^ 2 * g₂ (k * h) (D z i) ^ 2 ≤
            h * K * (A * Fintype.card ι + B * S) := by
          have : ∀ i ∈ Finset.univ, ∑ j, √(h * q j) ^ 2 * e j i ^ 2 * g₂ (k * h) (D z i) ^ 2 ≤
              h * K * (A + B * ‖D z i‖ ^ 2) := by
            intro i _
            have b1 : ∑ j, √(h * q j) ^ 2 * e j i ^ 2 * g₂ (k * h) (D z i) ^ 2 =
                h * ((∑ j, q j * e j i ^ 2) * g₂ (k * h) (D z i) ^ 2) := by
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Real.sq_sqrt (mul_nonneg hh.le (hq j))]; ring
            have b0 : 0 ≤ ∑ j, q j * e j i ^ 2 :=
              Finset.sum_nonneg fun j _ => mul_nonneg (hq j) (sq_nonneg _)
            rw [b1, mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul (hK i) (hb _ _).2.2 (sq_nonneg _)
              (b0.trans (hK i))) hh.le
          refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hSdef]; ring
        rw [a1]
        have a5 := mul_le_mul_of_nonneg_left a3 (sq_nonneg h)
        have a6 := mul_le_mul_of_nonneg_left a2 (by positivity : 0 ≤ 2 * h)
        have a7 := mul_le_mul_of_nonneg_right hcfl (mul_nonneg hh.le hS0)
        nlinarith
      rw [integral_add (hint k) (integrable_const _)] at key
      simp only [integral_const, probReal_univ, one_smul] at key
      push_cast
      linarith
