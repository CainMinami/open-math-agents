import OMAStatements.S_mo_96878_c2
import Mathlib

/-!
Square the identity `W' = (W + S - A) + (I + R)` using `(W + S - A)(I + R) = -I (I + R)`; this gives
`W'² = (W + S - A)² + R² - I²`. Take means, and cancel `E W'² = E W²` by stationarity.
-/

namespace VacQueue

open MeasureTheory ProbabilityTheory OMA.S_mo_96878_c2

lemma lin (h : ℝ) (v : ℕ → ℝ) (w s a : ℝ) :
    idle w s a + vacWait h v w s a = nextWait h v w s a - (w + (s - a)) := by
  unfold idle nextWait
  rcases le_total (a - (w + s)) 0 with h1 | h1
  · rw [max_eq_right h1, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h1, max_eq_right (by linarith)]; ring

lemma quad (h : ℝ) (v : ℕ → ℝ) (w s a : ℝ) :
    vacWait h v w s a ^ 2 - idle w s a ^ 2 = nextWait h v w s a ^ 2 - (w + (s - a)) ^ 2 := by
  unfold idle nextWait
  rcases le_or_gt (a - (w + s)) 0 with h1 | h1
  · have : vacWait h v w s a = 0 := by rw [vacWait, if_neg (not_lt.mpr h1)]
    rw [this, max_eq_right h1, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h1.le, max_eq_right (by linarith)]; ring

lemma vacWait_nonneg (h : ℝ) (v : ℕ → ℝ) (w s a : ℝ) : 0 ≤ vacWait h v w s a := by
  unfold vacWait serviceStart
  split_ifs
  · exact sub_nonneg.mpr (le_max_left _ _)
  · exact le_rfl

lemma vacStart_phase_le (h : ℝ) (v : ℕ → ℝ) {r : ℝ} (hr : 0 < r) : vacStart h v (phase h v r) ≤ r := by
  rcases hp : phase h v r with _ | k
  · simp [vacStart, hr.le]
  · have hk : k < sInf {n | r ≤ vacStart h v (n + 1)} := by
      change k < phase h v r
      omega
    have := Nat.notMem_of_lt_sInf hk
    exact (not_le.mp this).le

lemma vacWait_le {h B : ℝ} {v : ℕ → ℝ} (hv : ∀ i, 0 ≤ v i ∧ v i ≤ B) (w s a : ℝ) :
    vacWait h v w s a ≤ B := by
  have hB : 0 ≤ B := (hv 0).1.trans (hv 0).2
  unfold vacWait serviceStart
  split_ifs with h1
  · have h2 := vacStart_phase_le h v h1
    have h3 := (hv (phase h v (a - (w + s)))).2
    rw [sub_le_iff_le_add]
    exact max_le (by linarith) (by linarith)
  · exact hB

end VacQueue

open MeasureTheory ProbabilityTheory OMA.S_mo_96878_c2 VacQueue in
theorem OMA.solution : type_of% @OMA.S_mo_96878_c2.main := by
  intro Ω _ P _ W S A V h hW hS hA hind hst hlt
  have hX : MemLp (fun ω => S ω - A ω) 2 P := hS.sub hA
  have hN : MemLp (fun ω => nextWait h (V ω) (W ω) (S ω) (A ω)) 2 P := hst.memLp_iff.mpr hW
  have hWX : MemLp (fun ω => W ω + (S ω - A ω)) 2 P := hW.add hX
  have one : (1 : ENNReal) ≤ 2 := by norm_num
  have iW := hW.integrable one
  have iX := hX.integrable one
  have iN := hN.integrable one
  have eX : ∫ ω, (S ω - A ω) ∂P = ∫ ω, S ω ∂P - ∫ ω, A ω ∂P :=
    integral_sub (hS.integrable one) (hA.integrable one)
  have eN : ∫ ω, nextWait h (V ω) (W ω) (S ω) (A ω) ∂P = ∫ ω, W ω ∂P := hst.integral_eq
  have eN2 : ∫ ω, nextWait h (V ω) (W ω) (S ω) (A ω) ^ 2 ∂P = ∫ ω, W ω ^ 2 ∂P :=
    (hst.comp (measurable_id.pow_const 2)).integral_eq
  have e1 : ∫ ω, A ω ∂P - ∫ ω, S ω ∂P =
      ∫ ω, (idle (W ω) (S ω) (A ω) + vacWait h (V ω) (W ω) (S ω) (A ω)) ∂P := by
    simp_rw [lin]
    rw [integral_sub iN (hWX.integrable one), integral_add iW iX, eN, eX]
    ring
  have iWX : Integrable (fun ω => W ω * (S ω - A ω)) P := hW.integrable_mul hX
  have eprod : ∫ ω, W ω * (S ω - A ω) ∂P = (∫ ω, W ω ∂P) * ∫ ω, (S ω - A ω) ∂P :=
    hind.integral_mul_eq_mul_integral hW.1 hX.1
  have iG : Integrable (fun ω => vacWait h (V ω) (W ω) (S ω) (A ω) ^ 2 - idle (W ω) (S ω) (A ω) ^ 2) P := by
    simp_rw [quad]
    exact hN.integrable_sq.sub hWX.integrable_sq
  have e2 : ∫ ω, (vacWait h (V ω) (W ω) (S ω) (A ω) ^ 2 - idle (W ω) (S ω) (A ω) ^ 2) ∂P =
      2 * (∫ ω, W ω ∂P) * (∫ ω, A ω ∂P - ∫ ω, S ω ∂P) - ∫ ω, (S ω - A ω) ^ 2 ∂P := by
    simp_rw [quad]
    rw [integral_sub hN.integrable_sq hWX.integrable_sq, eN2]
    have : ∫ ω, (W ω + (S ω - A ω)) ^ 2 ∂P =
        ∫ ω, W ω ^ 2 ∂P + 2 * ∫ ω, W ω * (S ω - A ω) ∂P + ∫ ω, (S ω - A ω) ^ 2 ∂P := by
      have i2 : Integrable (fun ω => W ω ^ 2 + 2 * (W ω * (S ω - A ω))) P :=
        hW.integrable_sq.add (iWX.const_mul 2)
      rw [← integral_const_mul, ← integral_add hW.integrable_sq (iWX.const_mul 2),
        ← integral_add i2 hX.integrable_sq]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by ring)
    rw [this, eprod, eX]
    ring
  have hpos : 0 < ∫ ω, A ω ∂P - ∫ ω, S ω ∂P := sub_pos.mpr hlt
  have e3 : ∫ ω, W ω ∂P = (∫ ω, (S ω - A ω) ^ 2 ∂P +
        ∫ ω, (vacWait h (V ω) (W ω) (S ω) (A ω) ^ 2 - idle (W ω) (S ω) (A ω) ^ 2) ∂P) /
      (2 * (∫ ω, A ω ∂P - ∫ ω, S ω ∂P)) := by
    rw [e2, eq_div_iff (by positivity)]; ring
  refine ⟨e1, e3, fun B hB => ?_⟩
  have hle : ∫ ω, (vacWait h (V ω) (W ω) (S ω) (A ω) ^ 2 - idle (W ω) (S ω) (A ω) ^ 2) ∂P ≤
      B * (∫ ω, A ω ∂P - ∫ ω, S ω ∂P) := by
    rw [e1, ← integral_const_mul]
    refine integral_mono iG ?_ fun ω => ?_
    · refine Integrable.const_mul ?_ B
      simp_rw [lin]
      exact iN.sub (hWX.integrable one)
    · have r0 := vacWait_nonneg h (V ω) (W ω) (S ω) (A ω)
      have rB := vacWait_le (h := h) (hB ω) (W ω) (S ω) (A ω)
      have i0 : 0 ≤ idle (W ω) (S ω) (A ω) := le_max_right _ _
      have hB0 : 0 ≤ B := r0.trans rB
      change vacWait h (V ω) (W ω) (S ω) (A ω) ^ 2 - idle (W ω) (S ω) (A ω) ^ 2 ≤
        B * (idle (W ω) (S ω) (A ω) + vacWait h (V ω) (W ω) (S ω) (A ω))
      nlinarith [mul_nonneg hB0 i0, mul_nonneg r0 (sub_nonneg.mpr rB), sq_nonneg (idle (W ω) (S ω) (A ω))]
  rw [e3, add_div]
  refine add_le_add le_rfl ?_
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith
