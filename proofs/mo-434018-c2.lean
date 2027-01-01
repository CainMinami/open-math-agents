import OMAStatements.S_mo_434018_c2
import Mathlib

namespace OMA_Helpers
open ArithmeticFunction Real

lemma hs_congr {ι : Type*} {f g : ι → ℝ} {S : ℝ} (h : HasSum f S) (e : ∀ n, g n = f n) :
    HasSum g S := by
  rwa [funext e]

lemma q_lt_one {x : ℝ} (hx : 0 < x) : exp (-2 / x) < 1 := by
  rw [← Real.exp_zero]
  exact Real.exp_lt_exp.mpr (div_neg_of_neg_of_pos (by norm_num) hx)

lemma pnat_hasSum {h : ℕ → ℝ} (h0 : h 0 = 0) {S : ℝ} :
    HasSum (fun n : ℕ+ => h n) S ↔ HasSum h S := by
  refine Function.Injective.hasSum_iff (f := h) PNat.coe_injective ?_
  intro x hx
  rcases Nat.eq_zero_or_pos x with rfl | hp
  · exact h0
  · exact absurd ⟨⟨x, hp⟩, rfl⟩ hx

lemma lam (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ n) {q : ℝ} (q0 : 0 < q) (q1 : q < 1) {S : ℝ}
    (hS : HasSum (fun m : ℕ => (∑ d ∈ m.divisors, f d) * q ^ m) S) :
    HasSum (fun n : ℕ => f n * (q ^ n / (1 - q ^ n))) S := by
  have f0 : f 0 = 0 := by simpa using hf 0
  have hq : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg q0.le]
  have hF : Summable (fun c : ℕ+ × ℕ+ => f c.2 * q ^ (c.1 * c.2 : ℕ)) := by
    refine Summable.of_norm_bounded (summable_prod_mul_pow 1 hq) ?_
    intro c
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), pow_one]
    exact mul_le_mul_of_nonneg_right (hf _) (by positivity)
  obtain ⟨T, hT⟩ := hF
  have h1 : HasSum (fun m : ℕ+ => (∑ d ∈ (m : ℕ).divisors, f d) * q ^ (m : ℕ)) T := by
    refine (sigmaAntidiagonalEquivProd.hasSum_iff.mpr hT).sigma ?_
    intro m
    have h := hasSum_fintype (fun x : Nat.divisorsAntidiagonal m => f x.1.2 * q ^ (x.1.1 * x.1.2))
    have key : ∑ x : Nat.divisorsAntidiagonal m, f x.1.2 * q ^ (x.1.1 * x.1.2)
        = (∑ d ∈ (m : ℕ).divisors, f d) * q ^ (m : ℕ) := by
      rw [Finset.univ_eq_attach,
        (m : ℕ).divisorsAntidiagonal.sum_attach (fun x => f x.2 * q ^ (x.1 * x.2)),
        Finset.sum_mul, ← Nat.sum_divisorsAntidiagonal' (fun _ y => f y * q ^ (m : ℕ))]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [(Nat.mem_divisorsAntidiagonal.mp hx).1]
    rw [key] at h
    exact h
  have hTS : T = S := HasSum.unique
    ((pnat_hasSum (h := fun m : ℕ => (∑ d ∈ m.divisors, f d) * q ^ m) (by simp)).mp h1) hS
  subst hTS
  refine (pnat_hasSum (h := fun n : ℕ => f n * (q ^ n / (1 - q ^ n))) (by simp [f0])).mp ?_
  refine ((Equiv.prodComm ℕ+ ℕ+).hasSum_iff.mpr hT).prod_fiberwise ?_
  intro n
  have hn : q ^ (n : ℕ) < 1 := pow_lt_one₀ q0.le q1 n.ne_zero
  have hg := (hasSum_geometric_of_lt_one (by positivity) hn).mul_left (f n * q ^ (n : ℕ))
  have h2 := (Equiv.pnatEquivNat.hasSum_iff).mpr hg
  have e : f n * (q ^ (n : ℕ) / (1 - q ^ (n : ℕ))) = f n * q ^ (n : ℕ) * (1 - q ^ (n : ℕ))⁻¹ := by
    rw [div_eq_mul_inv, mul_assoc]
  show HasSum _ (f n * (q ^ (n : ℕ) / (1 - q ^ (n : ℕ))))
  rw [e]
  refine hs_congr h2 ?_
  intro k
  have hk : (k : ℕ) = k.natPred + 1 := (PNat.natPred_add_one k).symm
  show f n * q ^ ((k : ℕ) * (n : ℕ)) = f n * q ^ (n : ℕ) * (q ^ (n : ℕ)) ^ k.natPred
  rw [mul_assoc, ← pow_mul, ← pow_add, hk]
  congr 2
  ring

lemma one_sub_tanh {x : ℝ} {n : ℕ} (hn : n ≠ 0) (hx : 0 < x) :
    1 - tanh (n / x) = 2 * (exp (-2 / x) ^ n / (1 - exp (-2 / x) ^ n))
      - 4 * ((exp (-2 / x) ^ 2) ^ n / (1 - (exp (-2 / x) ^ 2) ^ n)) := by
  have hn' : (0:ℝ) < n := by positivity
  have e : exp (-2 / x) ^ n = (exp (n / x))⁻¹ ^ 2 := by
    rw [← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  rw [← pow_mul, mul_comm 2 n, pow_mul, e, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq,
    Real.cosh_eq, Real.exp_neg]
  have ha : 1 < exp (n / x) := Real.one_lt_exp_iff.mpr (by positivity)
  generalize exp (n / x) = a at ha
  have a0 : a ≠ 0 := by positivity
  have h1 : a ^ 2 - 1 ≠ 0 := by nlinarith
  have h2 : a ^ 2 + 1 ≠ 0 := by positivity
  have h3 : a ^ 4 - 1 ≠ 0 := by
    have : a ^ 4 - 1 = (a^2-1)*(a^2+1) := by ring
    rw [this]; exact mul_ne_zero h1 h2
  have h4 : 1 - a⁻¹ ^ 2 ≠ 0 := by
    have : 1 - a⁻¹ ^ 2 = (a^2-1)/a^2 := by field_simp
    rw [this]; positivity
  have h5 : 1 - (a⁻¹ ^ 2) ^ 2 ≠ 0 := by
    have : 1 - (a⁻¹ ^ 2) ^ 2 = (a^4-1)/a^4 := by field_simp
    rw [this]; positivity
  have e1 : a⁻¹ ^ 2 / (1 - a⁻¹ ^ 2) = 1 / (a^2-1) := by
    rw [div_eq_div_iff h4 h1]; field_simp
  have e2 : (a⁻¹ ^ 2) ^ 2 / (1 - (a⁻¹ ^ 2) ^ 2) = 1 / ((a^2-1)*(a^2+1)) := by
    rw [div_eq_div_iff h5 (mul_ne_zero h1 h2)]; field_simp; ring
  have e3 : 1 - (a - a⁻¹) / 2 / ((a + a⁻¹) / 2) = 2 / (a^2+1) := by
    field_simp; ring
  rw [e1, e2, e3]
  field_simp; ring

lemma comb (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ n) {x : ℝ} (hx : 0 < x) {S T : ℝ}
    (hS : HasSum (fun m : ℕ => (∑ d ∈ m.divisors, f d) * exp (-2 / x) ^ m) S)
    (hT : HasSum (fun m : ℕ => (∑ d ∈ m.divisors, f d) * (exp (-2 / x) ^ 2) ^ m) T) :
    HasSum (fun n : ℕ => (1 - tanh (n / x)) * f n) (2 * S - 4 * T) := by
  have f0 : f 0 = 0 := by simpa using hf 0
  have q1 : exp (-2 / x) < 1 := q_lt_one hx
  have q0 := Real.exp_pos (-2 / x)
  have h := ((lam f hf q0 q1 hS).mul_left 2).sub
    ((lam f hf (by positivity) (pow_lt_one₀ q0.le q1 two_ne_zero) hT).mul_left 4)
  refine hs_congr h ?_
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [f0]
  · rw [one_sub_tanh hn hx]; ring

lemma log_le_self' (n : ℕ) : Real.log n ≤ n := Real.log_le_self (Nat.cast_nonneg n)

lemma summ_log {q : ℝ} (q0 : 0 < q) (q1 : q < 1) : Summable (fun n : ℕ => Real.log n * q ^ n) := by
  have hq : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg q0.le]
  refine Summable.of_norm_bounded (summable_norm_pow_mul_geometric_of_norm_lt_one 1 hq) ?_
  intro n
  rw [norm_mul, norm_mul, pow_one, Real.norm_of_nonneg (Real.log_natCast_nonneg n),
    Real.norm_of_nonneg (Nat.cast_nonneg n)]
  exact mul_le_mul_of_nonneg_right (log_le_self' n) (norm_nonneg _)

lemma moeb (q : ℝ) :
    HasSum (fun m : ℕ => (∑ d ∈ m.divisors, ((moebius d : ℤ) : ℝ)) * q ^ m) q := by
  have h := hasSum_ite_eq 1 q
  refine hs_congr h ?_
  intro m
  have : (∑ d ∈ m.divisors, ((moebius d : ℤ) : ℝ)) = if m = 1 then 1 else 0 := by
    have h := congrArg (fun g : ArithmeticFunction ℤ => g m) moebius_mul_coe_zeta
    simp only [coe_mul_zeta_apply, one_apply] at h
    exact_mod_cast h
  rw [this]
  split_ifs with h1 <;> simp [h1]

lemma cheb (N : ℕ) : ∑ n ∈ Finset.range (N+1), vonMangoldt n ≤
      (exp 2 + 1) * Real.log 3 / 2 * N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h := Chebyshev.psi_le h1
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast] at h
  have e : Finset.range (N+1) = Finset.Icc 0 N := by
    ext a
    rw [Finset.mem_range, Finset.mem_Icc]
    omega
  rw [e]
  refine h.trans ?_
  have hs : 0 < √(N:ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hss : √(N:ℝ) * √(N:ℝ) = N := Real.mul_self_sqrt (by linarith)
  have hl : Real.log N ≤ √(N:ℝ) := by
    have := Real.log_le_sub_one_of_pos (half_pos hs)
    rw [Real.log_div hs.ne' two_ne_zero, Real.log_sqrt (by linarith)] at this
    linarith [Real.log_two_lt_d9]
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
  have h3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have he : 7 < exp 2 := by
    have : exp 2 = exp 1 * exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_one_gt_d9]
  have hA : (4:ℝ) ≤ (exp 2 + 1) * Real.log 3 / 2 := by nlinarith
  have hB := mul_le_mul_of_nonneg_right hA (by linarith : (0:ℝ) ≤ N)
  have hC := mul_le_mul_of_nonneg_left hl hs.le
  have hD := mul_le_mul_of_nonneg_right (by linarith [Real.log_two_lt_d9] : Real.log 4 ≤ 2)
    (by linarith : (0:ℝ) ≤ N)
  nlinarith

lemma expser (x : ℝ) :
    HasSum (fun k : ℕ => (2 * (-2 : ℝ)^k - 4 * (-4 : ℝ)^k) * (1/x)^k / k.factorial)
        (2*exp (-2 / x) - 4*exp (-2 / x)^2) := by
  have key : ∀ y : ℝ, HasSum (fun k : ℕ => y ^ k / k.factorial) (exp y) := by
    intro y
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp y
  have e : exp (-2 / x) ^ 2 = exp (-4 / x) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [e]
  refine hs_congr (((key (-2/x)).mul_left 2).sub ((key (-4/x)).mul_left 4)) ?_
  intro k
  rw [div_eq_mul_one_div (-2) x, div_eq_mul_one_div (-4) x, mul_pow, mul_pow]
  ring

end OMA_Helpers

open ArithmeticFunction Real in
theorem OMA.solution : type_of% @OMA.S_mo_434018_c2.main := by
  refine ⟨?_, OMA_Helpers.cheb⟩
  intro x hx q
  have q1 : q < 1 := OMA_Helpers.q_lt_one hx
  have q0 : 0 < q := Real.exp_pos (-2 / x)
  have s1 := OMA_Helpers.summ_log q0 q1
  have s2 := OMA_Helpers.summ_log (q := q ^ 2) (by positivity) (pow_lt_one₀ q0.le q1 two_ne_zero)
  refine ⟨?_, ?_, OMA_Helpers.expser x, s1, s2⟩
  · refine OMA_Helpers.comb (fun n => ((moebius n : ℤ) : ℝ)) ?_ hx
      (OMA_Helpers.moeb _) (OMA_Helpers.moeb _)
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h1 : |((moebius n : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
      exact h1.trans (by exact_mod_cast hn)
  · refine OMA_Helpers.comb (fun n => vonMangoldt n) ?_ hx ?_ ?_
    · intro n
      rw [abs_of_nonneg vonMangoldt_nonneg]
      exact vonMangoldt_le_log.trans (OMA_Helpers.log_le_self' n)
    · simp only [vonMangoldt_sum]; exact s1.hasSum
    · simp only [vonMangoldt_sum]; exact s2.hasSum
