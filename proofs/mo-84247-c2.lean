import OMAStatements.S_mo_84247_c2

noncomputable section

open Polynomial hiding bernoulli bernoulli_one
open Filter OMA.S_mo_84247_c2
open scoped Topology

namespace DyadicPowerSum

private def A (p : ℝ[X]) (r : ℝ) := ∑' n : ℕ, p.eval (n : ℝ) * (-r) ^ n

private lemma sp (p : ℝ[X]) {r : ℝ} (h : |r| < 1) :
    Summable (fun n : ℕ => p.eval (n : ℝ) * r ^ n) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add, add_mul] using hp.add hq
  | monomial n a =>
    simpa only [eval_monomial, mul_assoc] using
      (summable_pow_mul_geometric_of_norm_lt_one n (R := ℝ) h).mul_left a

private lemma sd (k : ℕ) {r : ℝ} (h : |r| < 1) :
    Summable (fun n : ℕ => ((n:ℝ)+1)^k * r^(n+1)) := by
  exact ((sp ((X+1)^k) h).mul_right r).congr fun n => by simp [pow_succ, mul_assoc]

private lemma inside : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r ∧ |r| < 1 ∧ |-r| < 1 := by
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r h
  have a : |r| < 1 := abs_lt.2 ⟨by linarith [h.1], h.2⟩
  exact ⟨h.1, a, by rwa [abs_neg]⟩

private lemma near : Tendsto (fun r : ℝ => r) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds

private lemma shift (p : ℝ[X]) {r : ℝ} (h : |-r| < 1) :
    A p r = p.eval 0 - r * A (taylor 1 p) r := by
  unfold A
  rw [(sp p h).tsum_eq_zero_add, sub_eq_add_neg, ← neg_mul, ← tsum_mul_left]
  congr 1
  · simp
  · exact tsum_congr fun n => by simp [taylor_eval, pow_succ]; ring

private lemma sub (p q : ℝ[X]) {r : ℝ} (h : |-r| < 1) : A (p - q) r = A p r - A q r := by
  simp only [A, eval_sub, sub_mul, (sp p h).tsum_sub (sp q h)]

/- 对多项式次数归纳。前向差分降低次数，移位恒等式的分母 1+r 在极限处非零。 -/
private lemma reg (p : ℝ[X]) : ∃ l, Tendsto (A p) (𝓝[<] 1) (𝓝 l) := by
  induction p using degree_lt_wf.induction with
  | h p ih =>
  rcases eq_or_ne p 0 with rfl | hp
  · exact ⟨0, by unfold A; simp⟩
  obtain ⟨l, hl⟩ :=
    ih _ (degree_sub_lt_right (degree_taylor p 1) hp (leadingCoeff_taylor 1 p))
  refine ⟨_, (((tendsto_const_nhds (x := p.eval 0)).sub (near.mul hl)).div
    (near.const_add 1) (by norm_num)).congr' ?_⟩
  filter_upwards [inside] with r hr
  simp only [Pi.div_apply]
  rw [sub _ _ hr.2.2, div_eq_iff (by linarith [hr.1])]
  linarith [shift p hr.2.2]

private lemma value (k : ℕ) :
    (((bernoulliFun (k+1) 2⁻¹ - bernoulliFun (k+1) 1) / (k+1) : ℝ) : ℂ) =
      (2 - ((2 : ℂ) ^ k)⁻¹) * riemannZeta (-(k : ℂ)) := by
  rw [riemannZeta_neg_nat_eq_bernoulli', bernoulliFun_eval_half, bernoulliFun_eval_one,
    bernoulliFun_eval_zero]
  rcases k with _ | k
  · norm_num [bernoulli_one, bernoulli'_one]
  · rw [bernoulli_eq_bernoulli'_of_ne_one (by omega : k+1+1 ≠ 1), if_neg (by omega)]
    push_cast
    field_simp
    ring

/- 把细网格拆成奇偶两部分，偶数项恰为粗网格项。 -/
private lemma splitSum (k : ℕ) {r : ℝ} (h : |r| < 1) :
    (damped k r + damped k (-r)) / 2^(k+1) = damped k (r^2) := by
  have h' : |-r| < 1 := by rwa [abs_neg]
  have s := (sd k h).add (sd k h')
  unfold damped
  rw [div_eq_iff (by positivity), mul_comm, ← (sd k h).tsum_add (sd k h'), ← tsum_mul_left,
    ← tsum_even_add_odd]
  · simp only [(odd_two_mul_add_one _).neg_pow, mul_neg, add_neg_cancel, tsum_zero, zero_add]
    refine tsum_congr fun n => ?_
    rw [show 2*n+1+1 = 2*(n+1) by ring, (even_two_mul _).neg_pow, pow_mul]
    push_cast
    rw [show 2*(n:ℝ)+1+1 = 2*(n+1) by ring, mul_pow]
    ring
  · simp [(odd_two_mul_add_one _).neg_pow, summable_zero]
  · exact s.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ two_ne_zero))

/- 原阻尼和至少与几何级数一样快地发散，故减项系数唯一。 -/
private lemma noFinite (k : ℕ) (l : ℝ) (hl : Tendsto (damped k) (𝓝[<] 1) (𝓝 l)) :
    False := by
  have h := ((tendsto_const_nhds (x := (1:ℝ))).sub near).mul hl
  refine absurd (le_of_tendsto_of_tendsto near h ?_) (by norm_num)
  filter_upwards [inside] with r hr
  have hs := summable_geometric_of_lt_one hr.1.le (lt_of_abs_lt hr.2.1)
  have h1 : r * (1-r)⁻¹ ≤ damped k r := by
    rw [← tsum_geometric_of_lt_one hr.1.le (lt_of_abs_lt hr.2.1), ← tsum_mul_left]
    refine (hs.mul_left r).tsum_le_tsum (fun n => ?_) (sd k hr.2.1)
    rw [pow_succ']
    have := hr.1
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by simp))
  rw [← div_eq_mul_inv, div_le_iff₀ (by linarith [lt_of_abs_lt hr.2.1])] at h1
  linarith

end DyadicPowerSum

open DyadicPowerSum

theorem OMA.solution : type_of% @OMA.S_mo_84247_c2.main := by
  intro k c L
  have ht : Tendsto (fun r : ℝ => 2 * damped k (r^2) - ((2:ℝ)^k)⁻¹ * damped k r)
      (𝓝[<] 1) (𝓝 ((bernoulliFun (k+1) 2⁻¹ - bernoulliFun (k+1) 1) / (k+1))) := by
    let g := ((Polynomial.bernoulli (k+1)).map (algebraMap ℚ ℝ)).comp (C 2⁻¹ * (X+1))
    have hg (x : ℝ) : g.eval x = bernoulliFun (k+1) ((x+1)/2) := by
      simp [g, bernoulliFun, div_eq_inv_mul]
    have hd : taylor 1 (taylor 1 g) - g = C ((k+1 : ℝ) / 2^k) * (X+1)^k := by
      refine Polynomial.funext fun x => ?_
      have h := congrArg (aeval (R := ℚ) ((x+1)/2)) (bernoulli_comp_one_add_X (k+1))
      simp [aeval_comp] at h
      simp [taylor_eval, g, eval_map_algebraMap]
      rw [show 2⁻¹ * (x+1+1+1) = 1 + (x+1)/2 by ring, show 2⁻¹ * (x+1) = (x+1)/2 by ring,
        h, div_pow]
      ring
    rw [show bernoulliFun (k+1) 2⁻¹ = g.eval 0 by simp [hg],
      show bernoulliFun (k+1) 1 = g.eval 1 by simp [hg, one_add_one_eq_two]]
    obtain ⟨l, hl⟩ := reg g
    have h := (((tendsto_const_nhds (x := g.eval 0)).sub (near.mul_const (g.eval 1))).sub
      (((tendsto_const_nhds (x := (1:ℝ))).sub (near.pow 2)).mul hl)).div
      (near.mul_const (k+1:ℝ)) (by positivity)
    simp at h
    refine h.congr' ?_
    filter_upwards [inside] with r hr
    have hm : damped k (-r) = -r * A ((X+1)^k) r := by
      rw [damped, A, ← tsum_mul_left]
      exact tsum_congr fun n => by simp [pow_succ]; ring
    have hc : A ((X+1)^k) r = 2^k / (k+1) * (A (taylor 1 (taylor 1 g)) r - A g r) := by
      rw [← sub _ _ hr.2.2, hd]
      simp only [A, eval_mul, eval_C, mul_assoc, tsum_mul_left]
      field_simp
    have h1 := shift g hr.2.2
    rw [shift (taylor 1 g) hr.2.2, taylor_eval, zero_add] at h1
    have := hr.1
    simp only [Pi.div_apply]
    rw [← splitSum k hr.2.1, hm, hc, h1]
    field_simp
    ring
  rw [← value, Complex.ofReal_inj]
  constructor
  · intro h
    obtain rfl : c = ((2:ℝ)^k)⁻¹ := by
      by_contra hn
      refine noFinite k _ (((ht.sub h).div_const (c - ((2:ℝ)^k)⁻¹)).congr fun r => ?_)
      rw [div_eq_iff (sub_ne_zero.2 hn)]
      ring
    exact ⟨rfl, tendsto_nhds_unique h ht⟩
  · rintro ⟨rfl, rfl⟩
    exact ht

end
