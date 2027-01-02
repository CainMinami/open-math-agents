import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2_H1_R1_H2_R1_H1_R1_H1_R1

-- Credit: @djinyus
-- Source: https://www.erdosproblems.com/142
-- OpenAI, Quasipolynomial Bounds for Arithmetic Progressions, September 2026.
-- Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf

/-
The integer bound in the weighted consequences section is stronger than the finite
test needed here. We only ask about length 155 and sets of exactly one
size at N = 2^(2^j). Translate the whole window through ZMod p. Each
element is counted exactly N times, so passing from these sparse scales
to all large primes has no loss in density. No primality is needed
for the averaging itself.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R2

open Finset Filter

theorem count_windows {p : ℕ} [NeZero p] (N : ℕ) (E : Finset (ZMod p)) :
    (∑ a : ZMod p, ((range N).filter fun i : ℕ => a + (i : ZMod p) ∈ E).card) =
      N * E.card := by
  simp_rw [card_filter]
  rw [sum_comm]
  have hits (i : ℕ) : (∑ a : ZMod p, if a + (i : ZMod p) ∈ E then 1 else 0 : ℕ) =
      E.card := by
    have h := Equiv.sum_comp (Equiv.addRight (i : ZMod p))
      (fun z => if z ∈ E then 1 else 0 : ZMod p → ℕ)
    refine h.trans ?_
    rw [← card_filter]
    simp
  simp_rw [hits]
  simp

/-- Only the interpolation of the numerical density threshold. -/
def H1 : Prop :=
  ∀ j p : ℕ, 1 ≤ j → 4 ≤ p → p < 2 ^ (2 ^ (j+1) : ℕ) →
    Real.exp ((Real.log (Real.log (p : ℝ)))^2 / 16) ≤ (2 : ℝ)^(j^2)

/-- A finite interval test at a single length, with no real parameters. -/
def H2 : Prop :=
  ∃ J : ℕ, ∀ j : ℕ, J ≤ j → ∀ T : Finset ℕ,
    T ⊆ range (2 ^ (2 ^ j : ℕ)) →
    T.card = (2 ^ (2 ^ j : ℕ)) / (2 ^ (j^2)) + 1 →
    ∃ b d : ℕ, 0 < d ∧ ∀ i : ℕ, i < 155 → b + i*d ∈ T

theorem transfer {p : ℕ} [NeZero p] {N D k : ℕ}
    (small : N ≤ p) (pos : 0 < N) (len : k ≤ 155)
    (test : ∀ T : Finset ℕ, T ⊆ range N → T.card = N/D + 1 →
      ∃ b d : ℕ, 0 < d ∧ ∀ i : ℕ, i < 155 → b + i*d ∈ T)
    (E : Finset (ZMod p))
    (free : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) :
    E.card * D ≤ p := by
  let W := fun a : ZMod p => (range N).filter fun i : ℕ => a + (i : ZMod p) ∈ E
  have bound (a : ZMod p) : (W a).card ≤ N/D := by
    by_contra! h
    obtain ⟨T,sub,card⟩ := exists_subset_card_eq (show N/D+1 ≤ (W a).card from h)
    have inside : T ⊆ range N := sub.trans (filter_subset _ _)
    obtain ⟨b,d,hd,ap⟩ := test T inside card
    have one := mem_range.mp (inside (ap 1 (by decide)))
    have dp : d < p := by omega
    apply free
    refine ⟨a + (b : ZMod p), d, ?_, ?_⟩
    · exact fun hz => (Nat.not_dvd_of_pos_of_lt hd dp) ((ZMod.natCast_eq_zero_iff d p).mp hz)
    · intro i hi
      have m := (mem_filter.mp (sub (ap i (hi.trans_le len)))).2
      simpa only [Nat.cast_add, Nat.cast_mul, add_assoc] using m
  have average : N*E.card ≤ p*(N/D) := by
    rw [← count_windows N E]
    calc
      _ ≤ ∑ _a : ZMod p, N/D := sum_le_sum (fun a _ => bound a)
      _ = _ := by simp [ZMod.card]
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    N * (E.card * D) = (N*E.card)*D := (mul_assoc _ _ _).symm
    _ ≤ p*(N/D)*D := Nat.mul_le_mul_right _ average
    _ ≤ N*p := by
      rw [mul_assoc, mul_comm N p]
      exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

open Real in
theorem interpolation : H1 := by
  intro j p hj hp hi
  have large : 1 ≤ (j : ℝ) := by exact_mod_cast hj
  have four : (2 : ℝ)^2 ≤ p := by exact_mod_cast hp
  have lo : 1 ≤ log (p : ℝ) := by
    have := log_le_log (by norm_num) four
    rw [log_pow] at this
    norm_num at this
    linarith [log_two_gt_d9]
  have upper : (p : ℝ) ≤ 2 ^ (2 ^ (j+1) : ℕ) := by exact_mod_cast hi.le
  have step : log (p : ℝ) ≤ (2 : ℝ)^(j+1) := by
    have h := log_le_log (by positivity) upper
    rw [log_pow] at h
    push_cast at h
    exact h.trans (mul_le_of_le_one_right (by positivity) (by linarith [log_two_lt_d9]))
  have last : log (log (p : ℝ)) ≤ 2*j := by
    have h := log_le_log (by linarith) step
    rw [log_pow] at h
    push_cast at h
    nlinarith [log_two_lt_d9]
  have sq := pow_le_pow_left₀ (log_nonneg lo) last 2
  have h : (log (log (p : ℝ)))^2 / 16 ≤ log ((2 : ℝ)^(j^2)) := by
    rw [log_pow]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left (le_of_lt log_two_gt_d9) (sq_nonneg (j : ℝ))]
  exact (exp_le_exp.mpr h).trans_eq (exp_log (by positivity))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  rintro interpolate ⟨J,test⟩ k _ len
  refine ⟨1,1/16,1,by norm_num,by norm_num,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop (2^(2^(J+1) : ℕ) : ℕ),
    eventually_ge_atTop (4 : ℕ)] with p high hp
  intro prime E free
  let _ : NeZero p := ⟨prime.ne_zero⟩
  let j := Nat.log 2 (Nat.log 2 p)
  have hj : J+1 ≤ j := Nat.le_log_of_pow_le (by decide)
    (Nat.le_log_of_pow_le (by decide) high)
  have lower : 2^(2^j : ℕ) ≤ p := by
    have hn : Nat.log 2 p ≠ 0 := by
      have : 1 ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by decide) (by omega)
      omega
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.pow_log_le_self 2 hn)).trans
      (Nat.pow_log_le_self 2 prime.ne_zero)
  have upper : p < 2^(2^(j+1) : ℕ) := by
    have hj' : Nat.log 2 p < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).trans_le
      (Nat.pow_le_pow_right (by decide) hj')
  have discrete := transfer lower (by positivity) len (test j (by omega)) E free
  have realbd : (E.card : ℝ) * (2 : ℝ)^(j^2) ≤ (p : ℝ) := by exact_mod_cast discrete
  have bound := (mul_le_mul_of_nonneg_left (interpolate j p (by omega) hp upper)
    (Nat.cast_nonneg (α := ℝ) E.card)).trans realbd
  rw [one_mul, show (1 : ℝ)+1 = 2 by norm_num, Real.rpow_two,
    show ∀ x : ℝ, -(1 / 16 : ℝ) * x = -(x / 16) by intro x; ring, Real.exp_neg,
    ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr bound

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R2
