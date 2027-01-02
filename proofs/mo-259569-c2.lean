import OMAStatements.S_mo_259569_c2
import Mathlib

namespace QuickhullAux

open Real Filter Topology

/-- Double family whose row sums and column sums give the two series. -/
private noncomputable def f (p : ℕ × ℕ) : ℝ :=
  (-1 : ℝ) ^ p.2 * (π ^ (2 * p.2 + 3) / (Nat.factorial (2 * p.2 + 3) : ℝ)) *
    (1 / 4 ^ (p.2 + 1)) ^ p.1

private noncomputable def w (k : ℕ) : ℝ := π ^ (2 * k + 3) / (Nat.factorial (2 * k + 3) : ℝ)

private lemma w_nonneg (k : ℕ) : 0 ≤ w k := by unfold w; positivity

private lemma w_summable : Summable w := by
  have h := Real.summable_pow_div_factorial π
  exact h.comp_injective (i := fun k : ℕ => 2 * k + 3) (fun a b h => by simp at h; exact h)

private lemma f_bound (n k : ℕ) : ‖f (n, k)‖ ≤ (1 / 4 : ℝ) ^ n * w k := by
  have h1 : ((1 : ℝ) / 4 ^ (k + 1)) ^ n ≤ (1 / 4) ^ n := by
    apply pow_le_pow_left₀ (by positivity)
    apply one_div_le_one_div_of_le (by norm_num)
    calc (4 : ℝ) = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : ‖f (n, k)‖ = w k * (1 / 4 ^ (k + 1)) ^ n := by
    unfold f w
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  rw [h2, mul_comm]
  exact mul_le_mul_of_nonneg_right h1 (w_nonneg k)

private lemma geo : Summable (fun n : ℕ => (1 / 4 : ℝ) ^ n) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

private lemma f_summable : Summable f := by
  refine Summable.of_norm_bounded (g := fun p : ℕ × ℕ => (1 / 4 : ℝ) ^ p.1 * w p.2)
    (geo.mul_of_nonneg w_summable (fun _ => by positivity) w_nonneg) ?_
  rintro ⟨n, k⟩; exact f_bound n k

private lemma hasSum_cast {u v : ℕ → ℝ} {a b : ℝ} (h1 : ∀ k, v k = u k) (h2 : b = a)
    (h : HasSum u a) : HasSum v b := by
  rw [h2, funext h1]; exact h

private lemma row (n : ℕ) : HasSum (fun k => f (n, k)) (π - 2 ^ n * sin (π / 2 ^ n)) := by
  have h := (Real.hasSum_sin (π / 2 ^ n)).mul_left ((2 : ℝ) ^ n)
  rw [← hasSum_nat_add_iff' 1] at h
  have h' := h.neg
  refine hasSum_cast ?_ ?_ h'
  · intro k
    unfold f
    have e : ((1 : ℝ) / 4 ^ (k + 1)) ^ n = 2 ^ n / (2 ^ n) ^ (2 * k + 3) := by
      have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
      have h2 : ((2 : ℝ) ^ n) ≠ 0 := by positivity
      rw [h4, div_pow, one_pow, ← pow_mul, ← pow_mul, div_eq_div_iff (by positivity) (by positivity),
        ← pow_mul, ← pow_add, one_mul]
      congr 1; ring
    simp only [show 2 * (k + 1) + 1 = 2 * k + 3 by ring]
    rw [e, div_pow, pow_succ (-1 : ℝ) k]
    ring
  · have h2 : ((2 : ℝ) ^ n) ≠ 0 := by positivity
    simp only [Finset.sum_range_one, Nat.mul_zero, Nat.zero_add, pow_zero, pow_one,
      Nat.factorial_one, Nat.cast_one, one_mul, div_one]
    field_simp
    ring

private lemma col (k : ℕ) : HasSum (fun n => f (n, k))
    ((-1 : ℝ) ^ k * (π ^ (2 * k + 3) / (Nat.factorial (2 * k + 3) : ℝ)) *
      (4 ^ (k + 1) / (4 ^ (k + 1) - 1))) := by
  have h1 : (1 : ℝ) < 4 ^ (k + 1) := one_lt_pow₀ (by norm_num) (by omega)
  have h := hasSum_geometric_of_lt_one (r := (1 : ℝ) / 4 ^ (k + 1)) (by positivity)
    (by rw [div_lt_one (by positivity)]; exact h1)
  have h' := h.mul_left ((-1 : ℝ) ^ k * (π ^ (2 * k + 3) / (Nat.factorial (2 * k + 3) : ℝ)))
  refine hasSum_cast (fun _ => rfl) ?_ h'
  congr 1
  have : (4 : ℝ) ^ (k + 1) - 1 ≠ 0 := by linarith
  have h0 : (4 : ℝ) ^ (k + 1) ≠ 0 := by positivity
  rw [← one_div, one_sub_div h0, one_div_div]

private lemma rows : HasSum (fun n : ℕ => π - 2 ^ n * sin (π / 2 ^ n)) (∑' p, f p) :=
  f_summable.hasSum.prod_fiberwise row

private lemma cols : HasSum (fun k : ℕ =>
    (-1 : ℝ) ^ k * (π ^ (2 * k + 3) / (Nat.factorial (2 * k + 3) : ℝ)) *
      (4 ^ (k + 1) / (4 ^ (k + 1) - 1))) (∑' p, f p) := by
  have h : HasSum (f ∘ Prod.swap) (∑' p, f p) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr f_summable.hasSum
  exact h.prod_fiberwise col

/-- Distance from the `2^n`-gon value to `π`. -/
private noncomputable def b (n : ℕ) : ℝ := π - 2 ^ n * sin (π / 2 ^ n)

private lemma b_bound (n : ℕ) : ‖b n‖ ≤ (1 / 4 : ℝ) ^ n * ∑' k, w k := by
  have h := tsum_of_norm_bounded (w_summable.hasSum.mul_left ((1 / 4 : ℝ) ^ n)) (f_bound n)
  rwa [(row n).tsum_eq] at h

private lemma nb_tendsto : Tendsto (fun n : ℕ => (n : ℝ) * b n) atTop (𝓝 0) := by
  have h := (tendsto_self_mul_const_pow_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
    (by norm_num)).mul_const (∑' k, w k)
  rw [zero_mul] at h
  refine squeeze_zero_norm (fun n => ?_) h
  rw [norm_mul, mul_assoc]
  simp only [Real.norm_natCast]
  exact mul_le_mul_of_nonneg_left (b_bound n) (Nat.cast_nonneg n)

open OMA.S_mo_259569_c2 in
private lemma term_eq (n : ℕ) : term (n + 1) = ((n : ℝ) + 1) * (b n - b (n + 1)) := by
  have h : π / 2 ^ n = 2 * (π / 2 ^ (n + 1)) := by
    rw [pow_succ]; field_simp
  unfold term b
  rw [h, sin_two_mul]
  push_cast
  ring

open OMA.S_mo_259569_c2 in
private lemma partial_sum (N : ℕ) :
    ∑ n ∈ Finset.range N, term (n + 1) = ∑ n ∈ Finset.range N, b n - N * b N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, term_eq]
    push_cast
    ring

open OMA.S_mo_259569_c2 in
private lemma term_nonneg (n : ℕ) : 0 ≤ term (n + 1) := by
  unfold term
  have h2 : (1 : ℝ) ≤ 2 ^ (n + 1) := one_le_pow₀ (by norm_num)
  have h : 0 ≤ sin (π / 2 ^ (n + 1)) :=
    sin_nonneg_of_nonneg_of_le_pi (by positivity) (div_le_self pi_pos.le h2)
  have h' := cos_le_one (π / 2 ^ (n + 1))
  have : 0 ≤ 1 - cos (π / 2 ^ (n + 1)) := by linarith
  positivity

open OMA.S_mo_259569_c2 in
private lemma terms : HasSum (fun n : ℕ => term (n + 1)) (∑' p, f p) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg term_nonneg]
  have h := (rows.tendsto_sum_nat).sub nb_tendsto
  rw [sub_zero] at h
  exact h.congr (fun N => (partial_sum N).symm)

/-- Absolute values of the terms of the alternating series. -/
private noncomputable def c (k : ℕ) : ℝ := w k * (4 ^ (k + 1) / (4 ^ (k + 1) - 1))

private lemma c_anti : Antitone c := by
  apply antitone_nat_of_succ_le
  intro k
  have h1 : (1 : ℝ) < 4 ^ (k + 1) := one_lt_pow₀ (by norm_num) (by omega)
  have hw : w (k + 1) ≤ w k := by
    unfold w
    have hf : (Nat.factorial (2 * (k + 1) + 3) : ℝ)
        = (2 * k + 5) * ((2 * k + 4) * (Nat.factorial (2 * k + 3) : ℝ)) := by
      rw [show 2 * (k + 1) + 3 = (2 * k + 3) + 1 + 1 by ring, Nat.factorial_succ,
        Nat.factorial_succ]
      push_cast; ring
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hF : (0 : ℝ) < (Nat.factorial (2 * k + 3) : ℝ) := by positivity
    have hpi : π ^ 2 ≤ (2 * k + 5) * (2 * k + 4) := by
      nlinarith [pi_lt_four, pi_pos]
    rw [hf, div_le_div_iff₀ (by positivity) hF,
      show π ^ (2 * (k + 1) + 3) = π ^ (2 * k + 3) * π ^ 2 by ring]
    have := mul_le_mul_of_nonneg_left hpi
      (show 0 ≤ π ^ (2 * k + 3) * (Nat.factorial (2 * k + 3) : ℝ) by positivity)
    linarith
  have hq : (4 : ℝ) ^ (k + 1 + 1) / (4 ^ (k + 1 + 1) - 1) ≤ 4 ^ (k + 1) / (4 ^ (k + 1) - 1) := by
    rw [pow_succ (4 : ℝ) (k + 1), div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  unfold c
  refine mul_le_mul hw hq ?_ (w_nonneg k)
  apply div_nonneg (by positivity)
  rw [pow_succ (4 : ℝ) (k + 1)]; linarith

private lemma alt : Tendsto (fun N => ∑ i ∈ Finset.range N, (-1 : ℝ) ^ i * c i) atTop
    (𝓝 (∑' p, f p)) := by
  refine cols.tendsto_sum_nat.congr (fun N => Finset.sum_congr rfl fun k _ => ?_)
  unfold c w; ring

private lemma lower : 4.7033 < ∑' p, f p := by
  have h := c_anti.alternating_series_le_tendsto alt 3
  refine lt_of_lt_of_le ?_ h
  have a := pi_gt_d6
  have a' := pi_lt_d6
  have l (n : ℕ) : (3.141592 : ℝ) ^ n ≤ π ^ n := pow_le_pow_left₀ (by norm_num) a.le n
  have u (n : ℕ) : π ^ n ≤ (3.141593 : ℝ) ^ n := pow_le_pow_left₀ pi_pos.le a'.le n
  have h3 := l 3
  have h5 := u 5
  have h7 := l 7
  have h9 := u 9
  have h11 := l 11
  have h13 := u 13
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c, w, Nat.factorial]
  norm_num at h3 h5 h7 h9 h11 h13 ⊢
  linarith

private lemma upper : ∑' p, f p < 4.7034 := by
  have h := c_anti.tendsto_le_alternating_series alt 3
  refine lt_of_le_of_lt h ?_
  have a := pi_gt_d6
  have a' := pi_lt_d6
  have l (n : ℕ) : (3.141592 : ℝ) ^ n ≤ π ^ n := pow_le_pow_left₀ (by norm_num) a.le n
  have u (n : ℕ) : π ^ n ≤ (3.141593 : ℝ) ^ n := pow_le_pow_left₀ pi_pos.le a'.le n
  have h3 := u 3
  have h5 := l 5
  have h7 := u 7
  have h9 := l 9
  have h11 := u 11
  have h13 := l 13
  have h15 := u 15
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c, w, Nat.factorial]
  norm_num at h3 h5 h7 h9 h11 h13 h15 ⊢
  linarith

end QuickhullAux

theorem OMA.solution : type_of% @OMA.S_mo_259569_c2.main := by
  refine ⟨_, QuickhullAux.terms, QuickhullAux.rows, QuickhullAux.cols, QuickhullAux.lower,
    QuickhullAux.upper, ?_⟩
  have h := QuickhullAux.upper
  have a := Real.pi_gt_d6
  norm_num at h a ⊢
  linarith
