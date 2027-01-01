import OMAStatements.S_mo_346997_c2

noncomputable section
open Finset Real Chebyshev
open ArithmeticFunction hiding log id

def M (n : ℕ) (x : ℝ) := ∑ i ∈ Ioc 0 n, (log x - log i)
def Q (n : ℕ) (x : ℝ) := ∑ i ∈ Ioc 0 n, (log x - log i)^2
def R (x : ℝ) := ψ x - x + (1 + eulerMascheroniConstant)

/- 按乘积归组的重排。 -/
lemma hyp (h : ℕ → ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ∑ m ∈ Ioc 0 (N / n), h n m =
      ∑ k ∈ Ioc 0 N, ∑ p ∈ k.divisorsAntidiagonal, h p.1 p.2 := by
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun p ↦ ⟨p.1 * p.2, p.1, p.2⟩) (fun p ↦ ⟨p.2.1, p.2.2⟩) ?_ ?_
    (fun _ _ ↦ rfl) ?_ (fun _ _ ↦ rfl) <;> rintro ⟨a, b⟩ H <;>
    simp only [mem_sigma, mem_Ioc, Nat.mem_divisorsAntidiagonal] at H ⊢
  · have := Nat.mul_pos H.1.1 H.2.1
    exact ⟨⟨this, mul_comm b a ▸ Nat.mul_le_of_le_div _ _ _ H.2.2⟩, trivial, this.ne'⟩
  · obtain ⟨⟨-, H⟩, rfl, h0⟩ := H
    have := CanonicallyOrderedAdd.mul_pos.mp (Nat.pos_of_ne_zero h0)
    exact ⟨⟨this.1, (Nat.le_mul_of_pos_right _ this.2).trans H⟩, this.2,
      (Nat.le_div_iff_mul_le this.1).mpr (mul_comm b.1 _ ▸ H)⟩
  · grind

lemma invA (F : ℝ → ℝ) (x : ℝ) (hx : 1 ≤ x) :
    F x * log x + ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * F (x / n) =
      ∑ d ∈ Ioc 0 ⌊x⌋₊, (moebius d : ℝ) *
        (log (x / d) * ∑ m ∈ Ioc 0 ⌊x / d⌋₊, F (x / d / m)) := by
  have h (k : ℕ) : ∑ p ∈ k.divisorsAntidiagonal,
      (moebius p.1 : ℝ) * (log (x / p.1) * F (x / p.1 / p.2)) =
        (Λ k + (1 : ArithmeticFunction ℝ) k * log (x / k)) * F (x / k) := by
    simp only [← moebius_mul_log_eq_vonMangoldt, ← coe_moebius_mul_coe_zeta, mul_apply,
      sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun p hp ↦ ?_
    obtain ⟨rfl, h0⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp h0
    simp [h1, h2, (one_pos.trans_le hx).ne', log_div, log_mul, div_div]
    ring
  simp only [Nat.floor_div_natCast, mul_sum, hyp, h, add_mul, sum_add_distrib]
  simp [one_apply, hx]
  ring

lemma log_step {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : a * (log b - log a) ≤ b - a := by
  rw [← log_div hb.ne' ha.ne']
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hb ha)) ha.le
  rwa [mul_sub, mul_div_cancel₀ _ ha.ne', mul_one] at h

/- 对数差的一次、二次矩。 -/
lemma moments {x : ℝ} (hx : 1 ≤ x) :
    x - 2 - log x ≤ M ⌊x⌋₊ x ∧ M ⌊x⌋₊ x ≤ x ∧ Q ⌊x⌋₊ x ≤ 8*x := by
  have key : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x →
      n * (log x - log n + 1) - 1 - log n ≤ M n x ∧ M n x ≤ n * (log x - log n + 1) ∧
        Q n x ≤ n * ((log x - log n)^2 + 2 * (log x - log n) + 3) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro _
      norm_num [M, Q]
      nlinarith [log_nonneg hx]
    | succ n hn ih =>
      intro h
      rw [Nat.cast_add_one] at h ⊢
      have hp : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
      have h0 : (0 : ℝ) < n := by linarith
      have h1 : (0 : ℝ) < n + 1 := by linarith
      obtain ⟨hl, hu, hq⟩ := ih (by linarith)
      have hd := log_step h0 h1
      have hd' := log_step h1 h0
      have hv := sub_nonneg.mpr (log_le_log h1 h)
      have hd0 := sub_nonneg.mpr (log_le_log h0 (show (n:ℝ) ≤ n+1 by linarith))
      unfold M Q at *
      simp only [sum_Ioc_succ_top (Nat.zero_le n), Nat.cast_add_one]
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  have hn := Nat.floor_pos.mpr hx
  have hp : (1 : ℝ) ≤ ⌊x⌋₊ := Nat.one_le_cast.mpr hn
  have h0 : (0 : ℝ) < ⌊x⌋₊ := by linarith
  have ha := Nat.floor_le (show 0 ≤ x by linarith)
  have hb := Nat.lt_floor_add_one x
  obtain ⟨hl, hu, hq⟩ := key _ hn ha
  have hd := log_step h0 (h0.trans_le ha)
  have hd0 := sub_nonneg.mpr (log_le_log h0 ha)
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

lemma sumR {x : ℝ} (hx : 1 ≤ x) :
    |∑ n ∈ Ioc 0 ⌊x⌋₊, R (x / n)| ≤ 2 * log x + 6 := by
  have hc : ∑ n ∈ Ioc 0 ⌊x⌋₊, ψ (x / n) = ⌊x⌋₊ * log x - M ⌊x⌋₊ x := by
    have h := sum_Ioc_mul_eq_sum_sum (zeta : ArithmeticFunction ℝ) Λ ⌊x⌋₊
    simp only [zeta_mul_vonMangoldt, log_apply] at h
    simp [M, h]
    exact sum_congr rfl fun n hn ↦ by simp [psi, Nat.floor_div_natCast, (mem_Ioc.mp hn).1.ne']
  have hH : ∑ n ∈ Ioc 0 ⌊x⌋₊, (n : ℝ)⁻¹ = harmonic ⌊x⌋₊ := by
    rw [harmonic_eq_sum_Icc]; push_cast; rfl
  simp only [R, sum_add_distrib, sum_sub_distrib, hc, sum_const, Nat.card_Ioc, tsub_zero,
    nsmul_eq_mul]
  simp only [div_eq_mul_inv, ← mul_sum, hH]
  have hn := Nat.floor_pos.mpr hx
  have hp : (1 : ℝ) ≤ ⌊x⌋₊ := Nat.one_le_cast.mpr hn
  have h0 : (0 : ℝ) < ⌊x⌋₊ := by linarith
  have hx0 : 0 < x := by linarith
  have ha := Nat.floor_le hx0.le
  have hb := Nat.lt_floor_add_one x
  have lo := eulerMascheroniSeq_lt_eulerMascheroniConstant ⌊x⌋₊
  have hi := eulerMascheroniConstant_lt_eulerMascheroniSeq' ⌊x⌋₊
  simp only [eulerMascheroniSeq, eulerMascheroniSeq', if_neg hn.ne'] at lo hi
  have hpos : 0 ≤ log x + 1 + eulerMascheroniConstant := by
    linarith [log_nonneg hx, one_half_lt_eulerMascheroniConstant]
  obtain ⟨hl, hu, -⟩ := moments hx
  rw [abs_le]
  constructor <;> nlinarith [eulerMascheroniConstant_lt_two_thirds, log_nonneg hx,
    log_step h0 hx0, log_step hx0 (show (0:ℝ) < ⌊x⌋₊ + 1 by positivity),
    sub_nonneg.mpr (log_le_log h0 ha)]

theorem OMA.solution : type_of% @OMA.S_mo_346997_c2.main := by
  refine ⟨invA, fun x hx ↦ ?_⟩
  obtain ⟨hl, hu, hq⟩ := moments hx
  have hr : |R x * log x + ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * R (x / n)| ≤ 28 * x := by
    rw [invA R x hx]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
      (g := fun n : ℕ ↦ 2 * (log x - log n)^2 + 6 * (log x - log n)) fun n hn ↦ ?_).trans ?_)
    · have hn0 := (mem_Ioc.mp hn).1
      have ht : 1 ≤ x / n := (one_le_div (by positivity)).mpr
        ((Nat.le_floor_iff (by linarith)).mp (mem_Ioc.mp hn).2)
      have hl := log_nonneg ht
      rw [abs_mul, abs_mul, abs_of_nonneg hl]
      refine (mul_le_of_le_one_left (mul_nonneg hl (abs_nonneg _))
        (by exact_mod_cast abs_moebius_le_one)).trans ?_
      have h := sumR ht
      rw [log_div (one_pos.trans_le hx).ne' (by positivity)] at h hl ⊢
      nlinarith
    · simp only [sum_add_distrib, ← mul_sum]
      unfold M Q at *
      linarith
  have hψ : ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n = ψ x := rfl
  simp only [R, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul, hψ] at hr
  have hS := sum_Ioc_mul_zeta_eq_sum Λ ⌊x⌋₊
  simp only [vonMangoldt_mul_zeta, log_apply, ← Nat.floor_div_natCast] at hS
  simp [M] at hl hu
  have h1 : ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * ⌊x / n⌋₊ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * (x / n) := by
    gcongr; exact Nat.floor_le (by positivity)
  have h2 : ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * (x / n) ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * (⌊x / n⌋₊ + 1) := by
    gcongr; exact (Nat.lt_floor_add_one _).le
  simp only [mul_add_one, sum_add_distrib, hψ] at h2
  have hx0 : 0 ≤ x := by linarith
  have hlog := log_nonneg hx
  have hψ8 : ψ x ≤ 8 * x := by
    nlinarith [psi_le_const_mul_self hx0, log_le_self (zero_le_four (α := ℝ))]
  obtain ⟨rl, ru⟩ := abs_le.mp hr
  rw [abs_le]
  constructor <;> nlinarith [one_half_lt_eulerMascheroniConstant,
    eulerMascheroniConstant_lt_two_thirds, log_le_self hx0, psi_nonneg x,
    Nat.floor_le hx0, Nat.lt_floor_add_one x]

end
