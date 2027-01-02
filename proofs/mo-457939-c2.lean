import OMAStatements.S_mo_457939_c2
import Mathlib

/-!
Proof of mo-457939-c2. Source of the argument: our own (the thread
https://mathoverflow.net/questions/457939 has no answer).
Credit: @Harry-Jing

Idea. Let `ν` be the law on `ℤ` of `G - 1`, where `G = 4^j` with probability
`1 / ((j+1)(j+2) 4^j)` for `j = 0, 1, 2, ...`, and `G = 0` otherwise. Then `E G = 1`, so `ν` has mean
zero, but the jumps `G ≥ 4^k` carry the part `1/(k+1)` of the mean. Take `μ = ν ⊗ ... ⊗ ν` on `ℤ^d`.

One coordinate `Z` of one walk: cut the time into blocks `T_k ≤ n < T_(k+1)` with
`T_k = (k+1) S_k 4^k`, `S_k` about `8 log (k+1)`.
* A jump `G ≥ 4^k` occurs before `T_(k+1)` with probability `O(S_(k+1) / (k+1))` (`jump_ν`).
* Without such jumps `Z` is a walk with drift `-1/(k+1)` and steps bounded by `4^k`; an exponential moment with
  parameter `4^(-k)` (`mgf_ν`, `chernoff`) and a union bound over the multiples of `4^k` (`grid`) show that
  the walk is below `-1` during the whole block, up to probability `O(1/(k+1))`.
So `Z ≥ -1` somewhere in block `k` with probability `O((k+1)^(-3/4))` (`block`).

If the hull meets the unit ball at a time `n` of block `k`, then some walk has first coordinate `≥ -1` and some walk
has second coordinate `≥ -1` at that time (`coord_of_meet`). The two coordinates are independent, so this has
probability `O((k+1)^(-3/2))`, which is summable, and Borel-Cantelli finishes the proof (`final`).
-/

open MeasureTheory ProbabilityTheory Filter
namespace HullAux

noncomputable def r (j : ℕ) : ℝ := 1 / (((j : ℝ) + 1) * ((j : ℝ) + 2))
noncomputable def q (j : ℕ) : ℝ := r j / 4 ^ j

lemma r_pos (j : ℕ) : 0 < r j := by unfold r; positivity
lemma q_pos (j : ℕ) : 0 < q j := by unfold q; have := r_pos j; positivity
lemma q_le_r (j : ℕ) : q j ≤ r j := by
  unfold q
  exact div_le_self (r_pos j).le (one_le_pow₀ (by norm_num))
lemma q_mul (j : ℕ) : q j * 4 ^ j = r j := by
  unfold q; field_simp

lemma sum_r (k : ℕ) : ∑ j ∈ Finset.range k, r j = 1 - 1 / ((k : ℝ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]; unfold r; push_cast; field_simp; ring

lemma hasSum_r : HasSum r 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => (r_pos j).le)]
  simp_rw [sum_r]
  simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

lemma sum_r_four (k : ℕ) :
    ∑ j ∈ Finset.range k, r j * 4 ^ j ≤ 3 * 4 ^ k / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ]
    refine (add_le_add_left ih _).trans ?_
    unfold r
    push_cast
    rw [div_add' _ _ _ (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : (0:ℝ) < 4 ^ k := by positivity
    have hk : (0:ℝ) ≤ k := by positivity
    rw [pow_succ]
    field_simp
    nlinarith [mul_nonneg hk hk]

lemma summable_q : Summable q :=
  Summable.of_nonneg_of_le (fun j => (q_pos j).le) q_le_r hasSum_r.summable

noncomputable def Q : ℝ := ∑' j, q j

lemma Q_le : Q ≤ 1 := by
  rw [← hasSum_r.tsum_eq]
  exact summable_q.tsum_le_tsum q_le_r hasSum_r.summable

noncomputable def w : ℕ → ℝ
  | 0 => 1 - Q
  | (j + 1) => q j

def pt : ℕ → ℤ
  | 0 => -1
  | (j + 1) => 4 ^ j - 1

lemma w_nonneg : ∀ j, 0 ≤ w j
  | 0 => by have := Q_le; simp only [w]; linarith
  | (j + 1) => (q_pos j).le

noncomputable def ν : Measure ℤ :=
  Measure.sum (fun i => ENNReal.ofReal (w i) • Measure.dirac (pt i))

lemma summable_shift {f : ℤ → ℝ} (hf : Summable fun j => q j * |f (4 ^ j - 1)|) :
    Summable (fun i => (ENNReal.ofReal (w i)).toReal * ‖f (pt i)‖) := by
  rw [← summable_nat_add_iff 1]
  refine hf.congr fun j => ?_
  rw [ENNReal.toReal_ofReal (w_nonneg _)]
  simp [w, pt]

lemma integrable_ν {f : ℤ → ℝ} (hf : Summable fun j => q j * |f (4 ^ j - 1)|) : Integrable f ν :=
  integrable_sum_dirac (fun _ => ENNReal.ofReal_ne_top) (summable_shift hf)

lemma hasSum_ν {f : ℤ → ℝ} (hf : Summable fun j => q j * |f (4 ^ j - 1)|) :
    HasSum (fun j => q j * f (4 ^ j - 1)) (∫ z, f z ∂ν - (1 - Q) * f (-1)) := by
  have h := hasSum_integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top) (summable_shift hf)
  have h2 := (hasSum_nat_add_iff' 1).2 h
  have e1 : ∀ j, (ENNReal.ofReal (w (j + 1))).toReal • f (pt (j + 1)) = q j * f (4 ^ j - 1) := by
    intro j
    rw [ENNReal.toReal_ofReal (w_nonneg _)]
    rfl
  have e2 : ∑ i ∈ Finset.range 1, (ENNReal.ofReal (w i)).toReal • f (pt i) = (1 - Q) * f (-1) := by
    rw [Finset.sum_range_one, ENNReal.toReal_ofReal (w_nonneg _)]
    rfl
  rw [e2] at h2
  simp only [e1] at h2
  exact h2

instance : IsProbabilityMeasure ν := by
  refine ⟨?_⟩
  have h1 : ∑' i, w i = 1 := by
    have hs : Summable w := by
      rw [← summable_nat_add_iff 1]; exact summable_q
    rw [hs.tsum_eq_zero_add]
    simp [w, Q]
  have hs : Summable w := by
    rw [← summable_nat_add_iff 1]; exact summable_q
  unfold ν
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg w_nonneg hs, h1, ENNReal.ofReal_one]

lemma four_sub (j : ℕ) : |((4 : ℝ) ^ j - 1)| ≤ 4 ^ j := by
  have : (1:ℝ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
  rw [abs_of_nonneg (by linarith)]; linarith

lemma summable_id : Summable fun j => q j * |((4 ^ j - 1 : ℤ) : ℝ)| := by
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (q_pos j).le (abs_nonneg _)) (fun j => ?_)
    hasSum_r.summable
  rw [← q_mul j]
  refine mul_le_mul_of_nonneg_left ?_ (q_pos j).le
  have := four_sub j
  push_cast
  exact this

lemma integrable_id_ν : Integrable (fun z : ℤ => (z : ℝ)) ν :=
  integrable_ν (f := fun z : ℤ => (z : ℝ)) summable_id

lemma mean_ν : ∫ z, (z : ℝ) ∂ν = 0 := by
  have h := hasSum_ν (f := fun z : ℤ => (z : ℝ)) summable_id
  have h2 : HasSum (fun j => q j * ((4 ^ j - 1 : ℤ) : ℝ)) (1 - Q) := by
    have h3 := hasSum_r.sub summable_q.hasSum
    have e : (fun j => q j * ((4 ^ j - 1 : ℤ) : ℝ)) = fun j => r j - q j := by
      funext j
      push_cast
      rw [mul_sub, q_mul, mul_one]
    rw [e]
    exact h3
  have := h.unique h2
  push_cast at this
  linarith

/-- truncated step -/
noncomputable def tr (k : ℕ) (z : ℤ) : ℝ := (if 0 ≤ z + 1 ∧ z + 1 < 4 ^ k then ((z + 1 : ℤ) : ℝ) else 0) - 1

lemma h_ge (k : ℕ) (z : ℤ) : -1 ≤ tr k z := by
  unfold tr
  split_ifs with hz
  · have : (0:ℝ) ≤ ((z + 1 : ℤ) : ℝ) := by exact_mod_cast hz.1
    linarith
  · linarith

lemma h_le (k : ℕ) (z : ℤ) : tr k z ≤ 4 ^ k := by
  have h4 : (0:ℝ) < 4 ^ k := by positivity
  unfold tr
  split_ifs with hz
  · have : ((z + 1 : ℤ) : ℝ) ≤ 4 ^ k := by exact_mod_cast hz.2.le
    linarith
  · linarith

lemma h_eq {k : ℕ} {z : ℤ} (hz : 0 ≤ z + 1 ∧ z + 1 < 4 ^ k) : tr k z = z := by
  unfold tr; rw [if_pos hz]; push_cast; ring

lemma h_x (k j : ℕ) : tr k (4 ^ j - 1) = (if j < k then (4:ℝ) ^ j else 0) - 1 := by
  unfold tr
  have h1 : (4:ℤ) ^ j < 4 ^ k ↔ j < k := pow_lt_pow_iff_right₀ (by norm_num)
  have h0 : (0:ℤ) ≤ 4 ^ j := by positivity
  simp [h1, h0]

lemma tail_q (k : ℕ) : ∑' j, q (j + k) ≤ 4 / 3 * r k / 4 ^ k := by
  have hg : HasSum (fun j : ℕ => r k / 4 ^ k * (1 / 4 : ℝ) ^ j) (r k / 4 ^ k * (1 - 1 / 4)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hle : ∀ j, q (j + k) ≤ r k / 4 ^ k * (1 / 4 : ℝ) ^ j := by
    intro j
    have hr : r (j + k) ≤ r k := by
      unfold r
      push_cast
      have hj : (0:ℝ) ≤ j := by positivity
      have hk : (0:ℝ) ≤ k := by positivity
      apply one_div_le_one_div_of_le (by positivity)
      gcongr <;> linarith
    unfold q
    calc r (j + k) / 4 ^ (j + k) ≤ r k / 4 ^ (j + k) := by gcongr
      _ = _ := by rw [pow_add, one_div, inv_pow]; field_simp
  calc _ ≤ _ := ((summable_nat_add_iff k).2 summable_q).tsum_le_tsum hle hg.summable
    _ = _ := by rw [hg.tsum_eq]; ring

lemma jump_ν (k : ℕ) :
    ν {z : ℤ | ¬ (0 ≤ z + 1 ∧ z + 1 < 4 ^ k)} ≤ ENNReal.ofReal (4 / 3 * r k / 4 ^ k) := by
  set s : Set ℤ := {z : ℤ | ¬ (0 ≤ z + 1 ∧ z + 1 < 4 ^ k)} with hs
  have hsm : MeasurableSet s := MeasurableSet.of_discrete
  have hval : ∀ j, s.indicator (fun _ => (1:ℝ)) (4 ^ j - 1) = if j < k then 0 else 1 := by
    intro j
    have h1 : (4:ℤ) ^ j < 4 ^ k ↔ j < k := pow_lt_pow_iff_right₀ (by norm_num)
    have h0 : (0:ℤ) ≤ 4 ^ j := by positivity
    by_cases hj : j < k <;> simp [hs, Set.indicator, h1, h0, hj]
  have hsum : Summable fun j => q j * |s.indicator (fun _ => (1:ℝ)) (4 ^ j - 1)| := by
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (q_pos j).le (abs_nonneg _)) (fun j => ?_)
      summable_q
    rw [hval]
    have := (q_pos j).le
    split_ifs <;> simp [this]
  have hH := hasSum_ν hsum
  have hint : ∫ z, s.indicator (fun _ => (1:ℝ)) z ∂ν = ν.real s := by
    rw [integral_indicator hsm]; simp
  have hm1 : s.indicator (fun _ => (1:ℝ)) (-1) = 0 := by
    simp [hs, Set.indicator]
  rw [hint, hm1, mul_zero, sub_zero] at hH
  have hle : ν.real s ≤ 4 / 3 * r k / 4 ^ k := by
    rw [← hH.tsum_eq, ← hH.summable.sum_add_tsum_nat_add k]
    have h1 : ∑ i ∈ Finset.range k, q i * s.indicator (fun _ => (1:ℝ)) (4 ^ i - 1) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [hval, if_pos (Finset.mem_range.1 hi), mul_zero]
    rw [h1, zero_add]
    refine le_trans (le_of_eq ?_) (tail_q k)
    refine tsum_congr fun j => ?_
    rw [hval, if_neg (by omega), mul_one]
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal hle

lemma integrable_exp_h (k : ℕ) (θ : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ζ : Ω → ℤ) (hζ : Measurable ζ) : Integrable (fun ω => Real.exp (θ * tr k (ζ ω))) P := by
  have hm : Measurable fun z : ℤ => Real.exp (θ * tr k z) := Measurable.of_discrete
  refine Integrable.of_bound (hm.comp hζ).aestronglyMeasurable (Real.exp (|θ| * (4 ^ k + 1)))
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.2
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h1 := h_ge k (ζ ω)
  have h2 := h_le k (ζ ω)
  have h4 : (0:ℝ) < 4 ^ k := by positivity
  rw [abs_le]
  constructor <;> linarith

lemma exp_le_quad {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : Real.exp y ≤ 1 + y + y ^ 2 := by
  have := Real.abs_exp_sub_one_sub_id_le (x := y) (by rw [abs_of_nonneg h0]; exact h1)
  have := (abs_le.1 this).2
  linarith

lemma mgf_ν (k : ℕ) (hk : 4 ≤ k) :
    ∫ z, Real.exp (1 / 4 ^ k * tr k z) ∂ν ≤ Real.exp (-(1 / (2 * ((k:ℝ) + 1) * 4 ^ k))) := by
  have h4 : (0:ℝ) < 4 ^ k := by positivity
  set θ : ℝ := 1 / 4 ^ k with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ4 : θ * 4 ^ k = 1 := by rw [hθ]; field_simp
  -- pull out exp(-θ)
  set f : ℤ → ℝ := fun z => Real.exp (θ * (tr k z + 1)) - 1 with hf
  have hval : ∀ j, f (4 ^ j - 1) = if j < k then Real.exp (θ * 4 ^ j) - 1 else 0 := by
    intro j
    simp only [hf, h_x]
    split_ifs <;> simp
  have hfin : HasSum (fun j => q j * f (4 ^ j - 1)) (∑ j ∈ Finset.range k, q j * f (4 ^ j - 1)) := by
    refine hasSum_sum_of_ne_finset_zero fun j hj => ?_
    rw [hval, if_neg (by simpa using hj), mul_zero]
  have hsum : Summable fun j => q j * |f (4 ^ j - 1)| := by
    refine hfin.summable.abs.congr fun j => ?_
    rw [abs_mul, abs_of_pos (q_pos j)]
  have hH := (hasSum_ν hsum).unique hfin
  have hm1 : f (-1) = 0 := by simp [hf, tr]
  rw [hm1, mul_zero, sub_zero] at hH
  have hbound : ∑ j ∈ Finset.range k, q j * f (4 ^ j - 1) ≤
      θ * (∑ j ∈ Finset.range k, r j) + θ ^ 2 * ∑ j ∈ Finset.range k, r j * 4 ^ j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    rw [hval, if_pos hj']
    have h4j : (0:ℝ) < 4 ^ j := by positivity
    have hle : θ * 4 ^ j ≤ 1 := by
      rw [← hθ4]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj'.le) hθ0.le
    have := exp_le_quad (by positivity) hle
    have h2 : Real.exp (θ * 4 ^ j) - 1 ≤ θ * 4 ^ j + (θ * 4 ^ j) ^ 2 := by linarith
    calc q j * (Real.exp (θ * 4 ^ j) - 1) ≤ q j * (θ * 4 ^ j + (θ * 4 ^ j) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (q_pos j).le
      _ = θ * (q j * 4 ^ j) + θ ^ 2 * (q j * 4 ^ j * 4 ^ j) := by ring
      _ = _ := by rw [q_mul]
  have hk' : (4:ℝ) ≤ k := by exact_mod_cast hk
  have hb2 : ∑ j ∈ Finset.range k, q j * f (4 ^ j - 1) ≤ θ - θ / (2 * ((k:ℝ) + 1)) := by
    refine hbound.trans ?_
    rw [sum_r]
    have h3 : θ ^ 2 * ∑ j ∈ Finset.range k, r j * 4 ^ j ≤ θ * (3 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
      refine (mul_le_mul_of_nonneg_left (sum_r_four k) (by positivity)).trans (le_of_eq ?_)
      calc θ ^ 2 * (3 * 4 ^ k / (((k : ℝ) + 1) * ((k : ℝ) + 2)))
          = θ * (θ * 4 ^ k) * (3 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by ring
        _ = _ := by rw [hθ4]; ring
    refine (add_le_add_right h3 _).trans ?_
    have h5 : 3 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ 1 / (2 * ((k:ℝ) + 1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h6 : 1 / ((k:ℝ) + 1) = 2 * (1 / (2 * ((k:ℝ) + 1))) := by field_simp
    rw [h6]
    have h7 : θ / (2 * ((k:ℝ) + 1)) = θ * (1 / (2 * ((k:ℝ) + 1))) := by ring
    rw [h7]
    nlinarith [mul_le_mul_of_nonneg_left h5 hθ0.le]
  have hI : ∫ z, Real.exp (θ * tr k z) ∂ν = Real.exp (-θ) * (∫ z, f z ∂ν + 1) := by
    have hfi : Integrable f ν := integrable_ν hsum
    have : ∫ z, f z ∂ν + 1 = ∫ z, (f z + 1) ∂ν := by
      rw [integral_add hfi (integrable_const _)]; simp
    rw [this, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [hf, sub_add_cancel]
    rw [← Real.exp_add]; congr 1; ring
  rw [hI, hH]
  have hE : ∑ j ∈ Finset.range k, q j * f (4 ^ j - 1) + 1 ≤ Real.exp (θ - θ / (2 * ((k:ℝ) + 1))) := by
    have := Real.add_one_le_exp (θ - θ / (2 * ((k:ℝ) + 1)))
    linarith
  refine (mul_le_mul_of_nonneg_left hE (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [← Real.exp_add]; congr 1
  rw [hθ]; field_simp; ring

section Walk

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ζ : ℕ → Ω → ℤ}

lemma chernoff (hm : ∀ t, Measurable (ζ t)) (hi : iIndepFun ζ P) (hl : ∀ t, P.map (ζ t) = ν)
    (k : ℕ) (hk : 4 ≤ k) (j : ℕ) :
    P.real {ω | -1 - 4 ^ k ≤ ∑ t ∈ Finset.range (j * 4 ^ k), tr k (ζ t ω)} ≤
      Real.exp 2 * Real.exp (-(1 / (2 * ((k:ℝ) + 1)))) ^ j := by
  have h4 : (0:ℝ) < 4 ^ k := by positivity
  have h41 : (1:ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
  set X : ℕ → Ω → ℝ := fun t ω => tr k (ζ t ω) with hX
  have htr : Measurable (tr k) := Measurable.of_discrete
  have hXm : ∀ t, Measurable (X t) := fun t => htr.comp (hm t)
  have hXi : iIndepFun X P := hi.comp (fun _ => tr k) (fun _ => htr)
  have hmgf : ∀ t, mgf (X t) P (1 / 4 ^ k) ≤ Real.exp (-(1 / (2 * ((k:ℝ) + 1) * 4 ^ k))) := by
    intro t
    refine le_trans (le_of_eq ?_) (mgf_ν k hk)
    have hme : Measurable fun z : ℤ => Real.exp (1 / 4 ^ k * tr k z) := Measurable.of_discrete
    rw [← hl t, integral_map (hm t).aemeasurable hme.aestronglyMeasurable]
    rfl
  have hint : Integrable (fun ω => Real.exp (1 / 4 ^ k *
      (∑ t ∈ Finset.range (j * 4 ^ k), X t) ω)) P :=
    hXi.integrable_exp_mul_sum hXm (fun t _ => integrable_exp_h k _ P (ζ t) (hm t))
  have hC := measure_ge_le_exp_mul_mgf (μ := P) (X := ∑ t ∈ Finset.range (j * 4 ^ k), X t)
    (-1 - 4 ^ k) (t := 1 / 4 ^ k) (by positivity) hint
  have hset : {ω | -1 - 4 ^ k ≤ ∑ t ∈ Finset.range (j * 4 ^ k), tr k (ζ t ω)} =
      {ω | -1 - 4 ^ k ≤ (∑ t ∈ Finset.range (j * 4 ^ k), X t) ω} := by
    ext ω; simp [hX]
  rw [hset]
  refine hC.trans ?_
  rw [hXi.mgf_sum hXm]
  refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun t _ => mgf_nonneg) (Real.exp_pos _).le
  · apply Real.exp_le_exp.2
    have : -(1 / (4:ℝ) ^ k) * (-1 - 4 ^ k) = 1 / 4 ^ k + 1 := by field_simp; ring
    rw [this]
    have : 1 / (4:ℝ) ^ k ≤ 1 := by rw [div_le_one h4]; exact h41
    linarith
  · refine (Finset.prod_le_prod (fun t _ => mgf_nonneg) (fun t _ => hmgf t)).trans (le_of_eq ?_)
    rw [Finset.prod_const, Finset.card_range, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    push_cast
    field_simp

lemma grid (hm : ∀ t, Measurable (ζ t)) (hi : iIndepFun ζ P) (hl : ∀ t, P.map (ζ t) = ν)
    (k : ℕ) (hk : 4 ≤ k) (m : ℕ) :
    P {ω | ∃ n, m * 4 ^ k ≤ n ∧ -1 ≤ ∑ t ∈ Finset.range n, tr k (ζ t ω)} ≤
      ENNReal.ofReal (Real.exp 2 * Real.exp (-(m / (2 * ((k:ℝ) + 1)))) * (4 * ((k:ℝ) + 1))) := by
  have h4 : 0 < 4 ^ k := by positivity
  set ρ : ℝ := Real.exp (-(1 / (2 * ((k:ℝ) + 1)))) with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hk0 : (0:ℝ) ≤ k := by positivity
  set y : ℝ := 1 / (2 * ((k:ℝ) + 1)) with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y ≤ 1 := by rw [hy, div_le_one (by positivity)]; linarith
  have hρ1 : ρ ≤ 1 - y / 2 := by
    have h1 : 1 + y ≤ Real.exp y := by have := Real.add_one_le_exp y; linarith
    have h2 : ρ * Real.exp y = 1 := by rw [hρ, ← Real.exp_add]; simp
    have h3 : ρ * (1 + y) ≤ 1 := (mul_le_mul_of_nonneg_left h1 hρ0.le).trans (le_of_eq h2)
    by_contra hcon
    push Not at hcon
    have h5 : (1 - y / 2) * (1 + y) < ρ * (1 + y) := mul_lt_mul_of_pos_right hcon (by linarith)
    nlinarith
  have hρlt : ρ < 1 := by linarith
  have hsub : {ω | ∃ n, m * 4 ^ k ≤ n ∧ -1 ≤ ∑ t ∈ Finset.range n, tr k (ζ t ω)} ⊆
      ⋃ i : ℕ, {ω | -1 - 4 ^ k ≤ ∑ t ∈ Finset.range ((m + i) * 4 ^ k), tr k (ζ t ω)} := by
    rintro ω ⟨n, hn, hs⟩
    obtain ⟨j, hj1, hj2⟩ : ∃ j, n ≤ j * 4 ^ k ∧ j * 4 ^ k ≤ n + 4 ^ k := by
      refine ⟨n / 4 ^ k + 1, ?_, ?_⟩
      · have := Nat.div_add_mod n (4 ^ k)
        have := Nat.mod_lt n h4
        rw [add_mul, one_mul, mul_comm]; omega
      · rw [add_mul, one_mul]
        have := Nat.div_mul_le_self n (4 ^ k)
        omega
    have hmj : m ≤ j := by
      by_contra hlt
      push Not at hlt
      have h1 : n = m * 4 ^ k ∨ m * 4 ^ k < n := by omega
      have h2 : j * 4 ^ k < m * 4 ^ k := (Nat.mul_lt_mul_right h4).2 hlt
      omega
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hmj
    refine Set.mem_iUnion.2 ⟨i, ?_⟩
    simp only [Set.mem_ofPred_eq]
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hj1
    rw [he, Finset.sum_range_add]
    have h6 : -(e:ℝ) ≤ ∑ t ∈ Finset.range e, tr k (ζ (n + t) ω) := by
      have := Finset.card_nsmul_le_sum (Finset.range e) (fun t => tr k (ζ (n + t) ω)) (-1)
        (fun t _ => h_ge k _)
      simpa using this
    have h7 : (e:ℝ) ≤ 4 ^ k := by
      have : e ≤ 4 ^ k := by omega
      exact_mod_cast this
    linarith
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  have hg : HasSum (fun i : ℕ => Real.exp 2 * ρ ^ m * ρ ^ i) (Real.exp 2 * ρ ^ m * (1 - ρ)⁻¹) :=
    (hasSum_geometric_of_lt_one hρ0.le hρlt).mul_left _
  have hterm : ∀ i : ℕ, P {ω | -1 - 4 ^ k ≤ ∑ t ∈ Finset.range ((m + i) * 4 ^ k), tr k (ζ t ω)} ≤
      ENNReal.ofReal (Real.exp 2 * ρ ^ m * ρ ^ i) := by
    intro i
    rw [← ofReal_measureReal]
    apply ENNReal.ofReal_le_ofReal
    refine (chernoff hm hi hl k hk (m + i)).trans (le_of_eq ?_)
    rw [pow_add]; ring
  refine (ENNReal.tsum_le_tsum hterm).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) hg.summable, hg.tsum_eq]
  apply ENNReal.ofReal_le_ofReal
  have h8 : ρ ^ m = Real.exp (-(m / (2 * ((k:ℝ) + 1)))) := by
    rw [hρ, ← Real.exp_nat_mul]; congr 1; rw [hy]; ring
  rw [← h8]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h9 : (4 * ((k:ℝ) + 1)) = (y / 2)⁻¹ := by rw [hy]; field_simp; norm_num
  rw [h9]
  exact inv_anti₀ (by positivity) (by linarith)

noncomputable def S (k : ℕ) : ℕ := ⌈8 * Real.log ((k:ℝ) + 1)⌉₊
noncomputable def T (k : ℕ) : ℕ := ((k + 1) * S k) * 4 ^ k
noncomputable def pk (k : ℕ) : ℝ := 251 * ((k:ℝ) + 1) ^ (1 / 4 : ℝ) / ((k:ℝ) + 1)

lemma S_le (k : ℕ) : (S (k + 1) : ℝ) ≤ 41 * ((k:ℝ) + 1) ^ (1 / 4 : ℝ) := by
  have hk : (0:ℝ) ≤ k := by positivity
  have hlog0 : 0 ≤ Real.log (((k + 1 : ℕ):ℝ) + 1) := Real.log_nonneg (by push_cast; linarith)
  have h1 : (S (k + 1) : ℝ) < 8 * Real.log (((k + 1 : ℕ):ℝ) + 1) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have h2 : Real.log (((k + 1 : ℕ):ℝ) + 1) ≤ 1 + Real.log ((k:ℝ) + 1) := by
    have h3 : Real.log (((k + 1 : ℕ):ℝ) + 1) ≤ Real.log (2 * ((k:ℝ) + 1)) :=
      Real.log_le_log (by positivity) (by push_cast; linarith)
    rw [Real.log_mul (by norm_num) (by positivity)] at h3
    have := Real.log_two_lt_d9
    linarith
  have h4 := Real.log_le_rpow_div (x := (k:ℝ) + 1) (ε := 1 / 4) (by positivity) (by norm_num)
  have h5 : (1:ℝ) ≤ ((k:ℝ) + 1) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have h6 : ((k:ℝ) + 1) ^ (1 / 4 : ℝ) / (1 / 4) = 4 * ((k:ℝ) + 1) ^ (1 / 4 : ℝ) := by ring
  rw [h6] at h4
  linarith

lemma block (hm : ∀ t, Measurable (ζ t)) (hi : iIndepFun ζ P) (hl : ∀ t, P.map (ζ t) = ν)
    (k : ℕ) (hk : 4 ≤ k) :
    P {ω | ∃ n, T k ≤ n ∧ n < T (k + 1) ∧ -1 ≤ ∑ t ∈ Finset.range n, (ζ t ω : ℝ)} ≤
      ENNReal.ofReal (pk k) := by
  have hk0 : (0:ℝ) ≤ k := by positivity
  have h4 : (0:ℝ) < 4 ^ k := by positivity
  set bad : Set ℤ := {z : ℤ | ¬ (0 ≤ z + 1 ∧ z + 1 < 4 ^ k)} with hbad
  have hsub : {ω | ∃ n, T k ≤ n ∧ n < T (k + 1) ∧ -1 ≤ ∑ t ∈ Finset.range n, (ζ t ω : ℝ)} ⊆
      (⋃ t ∈ Finset.range (T (k + 1)), ζ t ⁻¹' bad) ∪
      {ω | ∃ n, ((k + 1) * S k) * 4 ^ k ≤ n ∧ -1 ≤ ∑ t ∈ Finset.range n, tr k (ζ t ω)} := by
    rintro ω ⟨n, h1, h2, h3⟩
    by_cases hb : ∃ t ∈ Finset.range (T (k + 1)), ζ t ω ∈ bad
    · left
      obtain ⟨t, ht, hb⟩ := hb
      exact Set.mem_biUnion ht hb
    · right
      refine ⟨n, h1, h3.trans (le_of_eq ?_)⟩
      refine Finset.sum_congr rfl fun t ht => ?_
      have : ζ t ω ∉ bad := fun hc => hb ⟨t, Finset.mem_range.2 ((Finset.mem_range.1 ht).trans h2), hc⟩
      rw [hbad, Set.mem_ofPred_eq, not_not] at this
      exact (h_eq this).symm
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  have hJ : P (⋃ t ∈ Finset.range (T (k + 1)), ζ t ⁻¹' bad) ≤
      ENNReal.ofReal (T (k + 1) * (4 / 3 * r k / 4 ^ k)) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    have : ∀ t ∈ Finset.range (T (k + 1)), P (ζ t ⁻¹' bad) ≤ ENNReal.ofReal (4 / 3 * r k / 4 ^ k) := by
      intro t _
      rw [← Measure.map_apply (hm t) MeasurableSet.of_discrete, hl t]
      exact jump_ν k
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast]
  refine (add_le_add hJ (grid hm hi hl k hk ((k + 1) * S k))).trans ?_
  have hr := r_pos k
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hy1 : (1:ℝ) ≤ ((k:ℝ) + 1) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hS := S_le k
  have e1 : (T (k + 1) : ℝ) * (4 / 3 * r k / 4 ^ k) = 16 / 3 * S (k + 1) / ((k:ℝ) + 1) := by
    unfold T r
    push_cast
    rw [pow_succ]
    field_simp
    ring
  have e2 : Real.exp 2 * Real.exp (-((((k + 1) * S k : ℕ) : ℝ) / (2 * ((k:ℝ) + 1)))) * (4 * ((k:ℝ) + 1)) ≤
      32 / ((k:ℝ) + 1) := by
    have h1 : (((k + 1) * S k : ℕ) : ℝ) / (2 * ((k:ℝ) + 1)) = S k / 2 := by
      push_cast; field_simp
    rw [h1]
    have h2 : 8 * Real.log ((k:ℝ) + 1) ≤ S k := Nat.le_ceil _
    have h3 : Real.exp (-((S k : ℝ) / 2)) ≤ (((k:ℝ) + 1) ^ 4)⁻¹ := by
      have : Real.exp (-(4 * Real.log ((k:ℝ) + 1))) = (((k:ℝ) + 1) ^ 4)⁻¹ := by
        rw [Real.exp_neg, mul_comm, Real.exp_mul, Real.exp_log (by positivity)]
        norm_cast
      rw [← this]
      apply Real.exp_le_exp.2
      linarith
    have h4 : Real.exp 2 ≤ 8 := by
      have := Real.exp_one_lt_d9
      have h5 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [h5]
      nlinarith [Real.exp_pos 1]
    calc _ ≤ 8 * (((k:ℝ) + 1) ^ 4)⁻¹ * (4 * ((k:ℝ) + 1)) := by gcongr
      _ = 32 / ((k:ℝ) + 1) ^ 3 := by field_simp; norm_num
      _ ≤ 32 / ((k:ℝ) + 1) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        exact le_self_pow₀ (by linarith) (by norm_num)
  refine (add_le_add (le_of_eq e1) e2).trans ?_
  unfold pk
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

end Walk

lemma summable_pk_sq (C : ℝ) : Summable fun k => C * pk k ^ 2 := by
  apply Summable.mul_left
  have h1 : Summable fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ) :=
    (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by norm_num))
  refine (h1.mul_left (251 ^ 2)).congr fun k => ?_
  have hk : (0:ℝ) < (k:ℝ) + 1 := by positivity
  unfold pk
  push_cast
  rw [div_pow, mul_pow, ← Real.rpow_natCast (((k:ℝ) + 1) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hk.le,
    mul_div_assoc, ← Real.rpow_natCast ((k:ℝ) + 1) 2, ← Real.rpow_sub hk]
  norm_num

lemma T_ge (k : ℕ) (hk : 1 ≤ k) : k < T k := by
  have h1 : 1 ≤ S k := by
    unfold S
    apply Nat.one_le_ceil_iff.2
    have : (0:ℝ) < k := by exact_mod_cast hk
    have := Real.log_pos (x := (k:ℝ) + 1) (by linarith)
    positivity
  have h2 : k < 4 ^ k := Nat.lt_pow_self (by norm_num)
  unfold T
  calc k < 4 ^ k := h2
    _ = (1 * 1) * 4 ^ k := by ring
    _ ≤ _ := by gcongr; omega

lemma find_block (K n : ℕ) (hn : T K ≤ n) : ∃ k, K ≤ k ∧ T k ≤ n ∧ n < T (k + 1) := by
  classical
  have hex : ∃ i, n < T (K + i + 1) := ⟨n, by have := T_ge (K + n + 1) (by omega); omega⟩
  refine ⟨K + Nat.find hex, by omega, ?_, Nat.find_spec hex⟩
  by_cases h0 : Nat.find hex = 0
  · rw [h0]; exact hn
  · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    rw [show K + (Nat.find hex - 1) + 1 = K + Nat.find hex by omega] at this
    omega

section Hull

open OMA.S_mo_457939_c2

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Fin d → ℕ → Ω → (Fin d → ℤ)}

lemma driftless_pi : IsDriftless (Measure.pi (fun _ : Fin d => ν)) := by
  refine ⟨inferInstance, fun j => ?_⟩
  have hmp := measurePreserving_eval (fun _ : Fin d => ν) j
  have hme : Measurable fun z : ℤ => (z : ℝ) := Measurable.of_discrete
  constructor
  · exact hmp.integrable_comp_of_integrable integrable_id_ν
  · rw [← mean_ν]
    conv_rhs => rw [← hmp.map_eq]
    rw [integral_map hmp.measurable.aemeasurable hme.aestronglyMeasurable]

/-- all coordinates of all steps of all walks are jointly independent -/
lemma indep_all (hw : AreWalkSteps (Measure.pi (fun _ : Fin d => ν)) P ξ) :
    iIndepFun (fun (p : (Fin d × ℕ) × Fin d) ω => ξ p.1.1 p.1.2 ω p.2) P := by
  obtain ⟨hP, hm, hi, hl⟩ := hw
  have hmc : ∀ i t (c : Fin d), Measurable fun ω => ξ i t ω c :=
    fun i t c => (measurable_pi_apply c).comp (hm i t)
  refine iIndepFun_uncurry' (X := fun (p : Fin d × ℕ) (c : Fin d) ω => ξ p.1 p.2 ω c)
    (fun p c => hmc p.1 p.2 c) hi fun p => ?_
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun c => (hmc p.1 p.2 c).aemeasurable)]
  have h1 : ∀ c, P.map (fun ω => ξ p.1 p.2 ω c) = ν := by
    intro c
    have := Measure.map_map (μ := P) (measurable_pi_apply c) (hm p.1 p.2)
    rw [hl] at this
    rw [← (measurePreserving_eval (fun _ : Fin d => ν) c).map_eq]
    exact this.symm
  simp_rw [h1]
  exact hl p.1 p.2

lemma law_coord (hw : AreWalkSteps (Measure.pi (fun _ : Fin d => ν)) P ξ) (i : Fin d) (t : ℕ)
    (c : Fin d) : P.map (fun ω => ξ i t ω c) = ν := by
  obtain ⟨hP, hm, hi, hl⟩ := hw
  have := Measure.map_map (μ := P) (measurable_pi_apply c) (hm i t)
  rw [hl] at this
  rw [← (measurePreserving_eval (fun _ : Fin d => ν) c).map_eq]
  exact this.symm

/-- some walk has its coordinate `c` at least `-1` at some time of the block `k` -/
def B (ξ : Fin d → ℕ → Ω → (Fin d → ℤ)) (c : Fin d) (k : ℕ) : Set Ω :=
  {ω | ∃ i : Fin d, ∃ n, T k ≤ n ∧ n < T (k + 1) ∧ -1 ≤ ∑ t ∈ Finset.range n, (ξ i t ω c : ℝ)}

lemma B_le (hw : AreWalkSteps (Measure.pi (fun _ : Fin d => ν)) P ξ) (c : Fin d) (k : ℕ) (hk : 4 ≤ k) :
    P (B ξ c k) ≤ ENNReal.ofReal (d * pk k) := by
  have hP := hw.1
  have hsub : B ξ c k ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin d)),
      {ω | ∃ n, T k ≤ n ∧ n < T (k + 1) ∧ -1 ≤ ∑ t ∈ Finset.range n, (ξ i t ω c : ℝ)} := by
    rintro ω ⟨i, hi⟩
    exact Set.mem_biUnion (Finset.mem_univ i) hi
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have hb : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      P {ω | ∃ n, T k ≤ n ∧ n < T (k + 1) ∧ -1 ≤ ∑ t ∈ Finset.range n, (ξ i t ω c : ℝ)} ≤
        ENNReal.ofReal (pk k) := by
    intro i _
    refine block (ζ := fun t ω => ξ i t ω c) (fun t => (measurable_pi_apply c).comp (hw.2.1 i t)) ?_
      (fun t => law_coord hw i t c) k hk
    exact (indep_all hw).precomp (g := fun t : ℕ => ((i, t), c)) (fun a b hab => by simpa using hab)
  refine (Finset.sum_le_sum hb).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

lemma B_inter (hw : AreWalkSteps (Measure.pi (fun _ : Fin d => ν)) P ξ) {a b : Fin d} (hab : a ≠ b)
    (k : ℕ) : P (B ξ a k ∩ B ξ b k) = P (B ξ a k) * P (B ξ b k) := by
  classical
  let I := (Fin d × ℕ) × Fin d
  let η : I → Ω → ℤ := fun p ω => ξ p.1.1 p.1.2 ω p.2
  let F : Fin d → Finset I := fun c => (Finset.univ ×ˢ Finset.range (T (k + 1))) ×ˢ {c}
  have hdisj : Disjoint (F a) (F b) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    have hp2 := Finset.mem_singleton.1 (Finset.mem_product.1 hp).2
    have hq2 := Finset.mem_singleton.1 (Finset.mem_product.1 hq).2
    exact hab (hp2.symm.trans hq2)
  have hηm : ∀ p, Measurable (η p) := fun p => (measurable_pi_apply p.2).comp (hw.2.1 p.1.1 p.1.2)
  have hind := (indep_all hw).indepFun_finset (F a) (F b) hdisj hηm
  let D : ∀ c : Fin d, Set (F c → ℤ) := fun c => {v | ∃ i : Fin d, ∃ n, T k ≤ n ∧ n < T (k + 1) ∧
    -1 ≤ ∑ t ∈ Finset.range n, ((if h : ((i, t), c) ∈ F c then v ⟨((i, t), c), h⟩ else 0 : ℤ) : ℝ)}
  have hpre : ∀ c, B ξ c k = (fun ω (p : F c) => η p ω) ⁻¹' D c := by
    intro c
    ext ω
    show (∃ i : Fin d, ∃ n, T k ≤ n ∧ n < T (k + 1) ∧ -1 ≤ ∑ t ∈ Finset.range n, (ξ i t ω c : ℝ)) ↔
      (∃ i : Fin d, ∃ n, T k ≤ n ∧ n < T (k + 1) ∧
        -1 ≤ ∑ t ∈ Finset.range n, ((if _ : ((i, t), c) ∈ F c then ξ i t ω c else 0 : ℤ) : ℝ))
    refine exists_congr fun i => exists_congr fun n => and_congr_right fun h1 => and_congr_right fun h2 => ?_
    have : ∑ t ∈ Finset.range n, (ξ i t ω c : ℝ) =
        ∑ t ∈ Finset.range n, ((if _ : ((i, t), c) ∈ F c then ξ i t ω c else 0 : ℤ) : ℝ) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have hmem : ((i, t), c) ∈ F c :=
        Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ i,
          Finset.mem_range.2 ((Finset.mem_range.1 ht).trans h2)⟩, Finset.mem_singleton.2 rfl⟩
      rw [dif_pos hmem]
    rw [this]
  rw [hpre a, hpre b]
  exact hind.measure_inter_preimage_eq_mul _ _ ((Set.to_countable _).measurableSet)
    ((Set.to_countable _).measurableSet)

omit [MeasurableSpace Ω] in
lemma coord_of_meet {n : ℕ} {ω : Ω} (c : Fin d)
    (hmeet : ¬ Disjoint (hull ξ n ω) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    ∃ i : Fin d, -1 ≤ ∑ t ∈ Finset.range n, (ξ i t ω c : ℝ) := by
  by_contra hcon
  push Not at hcon
  apply hmeet
  rw [Set.disjoint_left]
  intro y hy hyB
  have hconv : Convex ℝ {z : EuclideanSpace ℝ (Fin d) | z c < -1} :=
    convex_halfSpace_lt (f := fun z : EuclideanSpace ℝ (Fin d) => z c)
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩ (-1)
  have hsub : hull ξ n ω ⊆ {z : EuclideanSpace ℝ (Fin d) | z c < -1} := by
    refine convexHull_min ?_ hconv
    rintro _ ⟨i, rfl⟩
    have := hcon i
    show ((∑ t ∈ Finset.range n, ξ i t ω c : ℤ) : ℝ) < -1
    push_cast
    exact this
  have h1 : y c < -1 := hsub hy
  have h2 : ‖y c‖ ≤ ‖y‖ := PiLp.norm_apply_le y c
  have h3 : ‖y‖ ≤ 1 := by simpa using hyB
  rw [Real.norm_eq_abs] at h2
  have := neg_abs_le (y c)
  linarith

lemma final (hd : 2 ≤ d) (hw : AreWalkSteps (Measure.pi (fun _ : Fin d => ν)) P ξ) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      Disjoint (hull ξ n ω) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have hP := hw.1
  let a : Fin d := ⟨0, by omega⟩
  let b : Fin d := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  have hpk : ∀ k, 0 ≤ pk k := fun k => by unfold pk; positivity
  have hle : ∀ k, P (B ξ a (k + 4) ∩ B ξ b (k + 4)) ≤ ENNReal.ofReal ((d:ℝ) ^ 2 * pk (k + 4) ^ 2) := by
    intro k
    rw [B_inter hw hab]
    refine (mul_le_mul' (B_le hw a (k + 4) (by omega)) (B_le hw b (k + 4) (by omega))).trans
      (le_of_eq ?_)
    have := hpk (k + 4)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hsum : (∑' k, P (B ξ a (k + 4) ∩ B ξ b (k + 4))) ≠ ⊤ := by
    have hs : Summable fun k => (d:ℝ) ^ 2 * pk (k + 4) ^ 2 :=
      (summable_nat_add_iff 4).2 (summable_pk_sq ((d:ℝ) ^ 2))
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  obtain ⟨K, hK⟩ := eventually_atTop.1 hω
  refine eventually_atTop.2 ⟨T (K + 4), fun n hn => ?_⟩
  by_contra hmeet
  obtain ⟨k, hk1, hk2, hk3⟩ := find_block (K + 4) n hn
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk1
  have := hK (K + k') (by omega)
  rw [show K + k' + 4 = K + 4 + k' by omega] at this
  apply this
  obtain ⟨i, hi⟩ := coord_of_meet a hmeet
  obtain ⟨j, hj⟩ := coord_of_meet b hmeet
  exact ⟨⟨i, n, hk2, hk3, hi⟩, ⟨j, n, hk2, hk3, hj⟩⟩

end Hull

end HullAux

theorem OMA.solution : type_of% @OMA.S_mo_457939_c2.main := by
  intro d hd
  exact ⟨Measure.pi (fun _ : Fin d => HullAux.ν), HullAux.driftless_pi,
    fun Ω _ P ξ hw => HullAux.final hd hw⟩
