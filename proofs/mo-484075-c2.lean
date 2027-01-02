import OMAStatements.S_mo_484075_c2
import Mathlib

namespace KummerSum
open OMA.S_mo_484075_c2

private noncomputable def P (k : ℕ) (x : ℝ) : ℝ := (ascPochhammer ℝ k).eval x

private lemma P_left (k : ℕ) (x : ℝ) : P (k + 1) x = x * P k (x + 1) := by
  simp [P, ascPochhammer_succ_left, Polynomial.eval_comp]

private lemma P_right (k : ℕ) (x : ℝ) : P (k + 1) x = P k x * (x + k) := by
  simp [P, ascPochhammer_succ_right]

private lemma P_pos (k : ℕ) {x : ℝ} (hx : 0 < x) : 0 < P k x := by
  induction k with
  | zero => simp [P]
  | succ k ih => rw [P_right]; positivity

private lemma P_mono (k : ℕ) {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : P k x ≤ P k y := by
  induction k with
  | zero => simp [P]
  | succ k ih =>
    rw [P_right, P_right]
    have := P_pos k hx
    have := P_pos k (hx.trans_le h)
    gcongr

private lemma P_sum (k n : ℕ) : (∑ p ∈ Finset.range (n + 1), P k (1 + p)) * (k + 1) = P (k + 1) (n + 1) := by
  induction n with
  | zero => simp only [zero_add, Finset.sum_range_one, P_right, Nat.cast_zero, add_zero]; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih, P_left, P_right]
    push_cast
    rw [show (1 + ((n : ℝ) + 1)) = n + 1 + 1 by ring]; ring

private lemma exp_sum (z : ℝ) : HasSum (fun k : ℕ => z ^ k / k.factorial) (Real.exp z) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp z

private lemma term_le {a c z : ℝ} (ha : 0 < a) (hac : a ≤ c) (hz : 0 < z) (k : ℕ) :
    0 ≤ P k a / (P k c * k.factorial) * z ^ k ∧ P k a / (P k c * k.factorial) * z ^ k ≤ z ^ k / k.factorial := by
  have h1 := P_pos k ha
  have h2 := P_pos k (ha.trans_le hac)
  have h3 := P_mono k ha hac
  refine ⟨by positivity, ?_⟩
  rw [div_mul_eq_div_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
  exact mul_le_of_le_one_left (by positivity) ((div_le_one h2).2 h3)

private lemma F_sum {a c z : ℝ} (ha : 0 < a) (hac : a ≤ c) (hz : 0 < z) :
    HasSum (fun k : ℕ => P k a / (P k c * k.factorial) * z ^ k) (F a c z) :=
  (Summable.of_nonneg_of_le (fun k => (term_le ha hac hz k).1) (fun k => (term_le ha hac hz k).2)
    (exp_sum z).summable).hasSum

private lemma F_ge {a c z : ℝ} (ha : 0 < a) (hac : a ≤ c) (hz : 0 < z) : 1 ≤ F a c z := by
  have h := le_hasSum (F_sum ha hac hz) 0 (fun k _ => (term_le ha hac hz k).1)
  simpa [P] using h

private lemma F_le {a c z : ℝ} (ha : 0 < a) (hac : a ≤ c) (hz : 0 < z) : F a c z ≤ Real.exp z :=
  hasSum_le (fun k => (term_le ha hac hz k).2) (F_sum ha hac hz) (exp_sum z)

private lemma layer (n : ℕ) {z : ℝ} (hz : 0 < z) :
    ∑ p ∈ Finset.range (n + 1), F (1 + p) (2 + n) z = (n + 1) * ((Real.exp z - 1) / z) := by
  have h1 : HasSum (fun k : ℕ => ∑ p ∈ Finset.range (n + 1), P k (1 + p) / (P k (2 + n) * k.factorial) * z ^ k)
      (∑ p ∈ Finset.range (n + 1), F (1 + p) (2 + n) z) := by
    refine hasSum_sum fun p hp => F_sum (by positivity) ?_ hz
    have : (p : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hp)
    linarith
  have h2 : HasSum (fun k : ℕ => z ^ (k + 1) / (k + 1).factorial) (Real.exp z - 1) := by
    have := (hasSum_nat_add_iff' 1).2 (exp_sum z)
    simpa using this
  have h3 := (h2.div_const z).mul_left ((n : ℝ) + 1)
  refine h1.unique (Eq.mpr (congrArg (fun f => HasSum f _) (funext fun k => ?_)) h3)
  have h4 := P_sum k n
  rw [P_left, show ((n : ℝ) + 1 + 1) = 2 + n by ring] at h4
  have h5 := P_pos k (show (0:ℝ) < 2 + n by positivity)
  have h6 : (∑ p ∈ Finset.range (n + 1), P k (1 + p)) = (n + 1) * P k (2 + n) / (k + 1) := by
    rw [eq_div_iff (by positivity)]; exact h4
  rw [← Finset.sum_mul, ← Finset.sum_div, h6, Nat.factorial_succ]
  push_cast
  field_simp
  ring

private lemma geo {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * r ^ n) ((1 + r) / (1 - r) ^ 3) := by
  have hr : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg h0.le]
  have a := (hasSum_choose_mul_geometric_of_norm_lt_one 2 hr).mul_left 2
  have b := hasSum_choose_mul_geometric_of_norm_lt_one 1 hr
  have h2 : (1 - r) ≠ 0 := by linarith
  have e : (1 + r) / (1 - r) ^ 3 = 2 * (1 / (1 - r) ^ (2 + 1)) - 1 / (1 - r) ^ (1 + 1) := by field_simp; ring
  rw [e]
  refine Eq.mpr (congrArg (fun f => HasSum f _) (funext fun n => ?_)) (a.sub b)
  · show _ = _
    have : (((n + 2).choose 2 : ℕ) : ℝ) = (n + 2) * (n + 1) / 2 := by
      rw [Nat.cast_choose_two]; push_cast; ring
    rw [this, Nat.choose_one_right]; push_cast; ring

private lemma arg (p q : ℕ) : (0:ℝ) < 1 + p ∧ (1 + p : ℝ) ≤ 2 + p + q :=
  ⟨by positivity, by linarith [(Nat.cast_nonneg q : (0:ℝ) ≤ q)]⟩

private lemma total {r z : ℝ} (h0 : 0 < r) (h1 : r < 1) (hz : 0 < z) :
    HasSum (fun x : ℕ × ℕ => ((x.1 : ℝ) + x.2 + 1) * r ^ (x.1 + x.2) * F (1 + x.1) (2 + x.1 + x.2) z) (N r z) := by
  set T : ℕ × ℕ → ℝ := fun x => ((x.1 : ℝ) + x.2 + 1) * r ^ (x.1 + x.2) * F (1 + x.1) (2 + x.1 + x.2) z with hT
  have hT0 : ∀ x, 0 ≤ T x := fun x => by
    have := F_ge (arg x.1 x.2).1 (arg x.1 x.2).2 hz
    have : 0 ≤ F (1 + x.1) (2 + x.1 + x.2) z := by linarith
    simp only [hT]; positivity
  have hfib : ∀ n : ℕ, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, T x = ((n : ℝ) + 1) ^ 2 * r ^ n * ((Real.exp z - 1) / z) := by
    intro n
    have e1 : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal n, T x = ((n : ℝ) + 1) * r ^ n * F (1 + x.1) (2 + n) z := by
      intro x hx
      have hx := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      have hx' : (x.1 : ℝ) + x.2 = n := by exact_mod_cast hx
      simp only [hT]
      rw [hx, add_assoc (2:ℝ), hx']
    rw [Finset.sum_congr rfl e1, ← Finset.mul_sum,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ => F (1 + i) (2 + n) z), Nat.succ_eq_add_one, layer n hz]
    ring
  have hclosed := (geo h0 h1).mul_right ((Real.exp z - 1) / z)
  rw [show (1 + r) / (1 - r) ^ 3 * ((Real.exp z - 1) / z) = N r z from mul_comm _ _] at hclosed
  have hf : ∀ n : ℕ, HasSum (fun y : Finset.HasAntidiagonal.antidiagonal n => T y) (((n : ℝ) + 1) ^ 2 * r ^ n * ((Real.exp z - 1) / z)) := by
    intro n; rw [← hfib n]; exact Finset.hasSum _ T
  let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  rw [← e.hasSum_iff]
  have hs : Summable (T ∘ e) := by
    refine (summable_sigma_of_nonneg fun x => hT0 _).2 ⟨fun n => (hf n).summable, ?_⟩
    refine hclosed.summable.congr fun n => ?_
    exact (hf n).tsum_eq.symm
  have h := hs.hasSum.sigma (fun n => (hf n : HasSum (fun y => (T ∘ e) ⟨n, y⟩) _))
  rw [← h.unique hclosed]; exact hs.hasSum

end KummerSum

open OMA.S_mo_484075_c2 KummerSum in
theorem OMA.solution : type_of% @OMA.S_mo_484075_c2.main := by
  refine ⟨fun n z hz => layer n hz, fun r z h0 h1 hz => total h0 h1 hz,
    fun p q => ⟨F_ge (arg p q).1 (arg p q).2 one_pos, F_le (arg p q).1 (arg p q).2 one_pos⟩, fun r h0 h1 => ?_⟩
  have hz : 0 < r ^ 2 := by positivity
  have ht := total h0 h1 hz
  have hle : ∀ x : ℕ × ℕ,
      ((x.1 : ℝ) + x.2 + 1) * r ^ (x.1 + x.2) * F (1 + x.1) (2 + x.1 + x.2) (r ^ 2) / Real.exp 1 ≤
        ((x.1 : ℝ) + x.2 + 1) * r ^ (x.1 + x.2) * (F (1 + x.1) (2 + x.1 + x.2) (r ^ 2) / F (1 + x.1) (2 + x.1 + x.2) 1) ∧
      ((x.1 : ℝ) + x.2 + 1) * r ^ (x.1 + x.2) * (F (1 + x.1) (2 + x.1 + x.2) (r ^ 2) / F (1 + x.1) (2 + x.1 + x.2) 1) ≤
        ((x.1 : ℝ) + x.2 + 1) * r ^ (x.1 + x.2) * F (1 + x.1) (2 + x.1 + x.2) (r ^ 2) := by
    intro x
    obtain ⟨a1, a2⟩ := arg x.1 x.2
    have b1 := F_ge a1 a2 hz
    have b2 := F_ge a1 a2 one_pos
    have b3 := F_le a1 a2 one_pos
    have b4 : 0 < F (1 + x.1) (2 + x.1 + x.2) 1 := by linarith
    have b5 : 0 ≤ F (1 + x.1) (2 + x.1 + x.2) (r ^ 2) := by linarith
    constructor
    · rw [mul_div_assoc]; gcongr
    · gcongr; exact div_le_self b5 b2
  have hs := Summable.of_nonneg_of_le (fun x => le_trans ?_ (hle x).1) (fun x => (hle x).2) ht.summable
  · exact ⟨_, hs.hasSum, hasSum_le (fun x => (hle x).1) (ht.div_const _) hs.hasSum,
      hasSum_le (fun x => (hle x).2) hs.hasSum ht⟩
  · have := F_ge (arg x.1 x.2).1 (arg x.1 x.2).2 hz
    have : 0 ≤ F (1 + x.1) (2 + x.1 + x.2) (r ^ 2) := by linarith
    positivity
