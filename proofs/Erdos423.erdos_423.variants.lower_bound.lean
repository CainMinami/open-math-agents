import FormalConjectures.ErdosProblems.«423»

/-!
# Explicit lower bound for the Hofstadter sequence

The project credits @Genbox with the original formalization. Retain the
incumbent's square-gap argument following Tang and Bolan. For a dyadic N,
the power P = 2(16N²)² cannot be represented on a plateau of the excess
extending from N through P. Iterating the exact quartic endpoint rather
than rounding it up to a higher power gives the denominator log 4.
-/
-- Source: https://www.erdosproblems.com/423
-- Source: https://arxiv.org/abs/2603.09939
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b30a2461d03f943f0c574537237cf39e61aa3a4e/proofs/Erdos423.erdos_423.variants.lower_bound.lean (via LTS Wiki)
open Erdos423 Finset Filter Asymptotics Real
namespace OMA.Hofstadter

private lemma even_divisor {d m : ℕ} (hd : 1 < d) (hm : d ∣ 2 ^ m) : Even d := by
  obtain ⟨_ | k, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hm
  · simp at hd
  · exact ⟨2 ^ k, by rw [pow_succ]; omega⟩

private lemma no_plateau {a : ℕ → ℕ} (ha : IsHofstadterSeq a) (d c : ℕ) (hN : 2 ≤ (2 : ℕ) ^ d) (hc : c ≤ 2 ^ d)
    (h9 : ∀ n, 2 ^ d ≤ n → n ≤ 512 * (2 ^ d) ^ 4 → a n = n + c) : False := by
  let N := 2 ^ d; change 2 ≤ N at hN; change c ≤ N at hc; change ∀ n, N ≤ n → n ≤ 512 * N ^ 4 → a n = n + c at h9
  have hN2 : N ≤ N ^ 2 := Nat.le_self_pow (by decide) _
  let S := ∑ l ∈ Ico 1 N, a l; let z := N + c - 1; let m := 4 + 2 * d; let t := 2 ^ m; let P := 2 ^ (2 * m + 1)
  have ht : t = 16 * N ^ 2 := by dsimp [t, m, N]; rw [pow_add, ← pow_mul, Nat.mul_comm 2 d]; norm_num
  have hP : P = 2 * t ^ 2 := by dsimp [P, t]; rw [pow_succ, two_mul, pow_add, pow_two, mul_comm]
  have hPt : 4 * t ≤ P := by rw [ht] at hP ⊢; nlinarith [sq_nonneg (N ^ 2 - 1)]
  have hNP : N + c ≤ P := by rw [ht] at hPt; omega
  have hS : S ≤ 2 * N ^ 2 := by
    have haN := h9 N le_rfl (by have := Nat.le_self_pow (by decide : 4 ≠ 0) N; omega)
    calc S ≤ ∑ _ ∈ Ico 1 N, (N + c) := sum_le_sum fun l hl => by
          have h := mem_Ico.1 hl; rw [← haN]; exact ((ha.lt_iff_lt h.1 (by omega)).2 h.2).le
      _ ≤ N * (N + c) := by rw [sum_const, smul_eq_mul, Nat.card_Ico]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ ≤ 2 * N ^ 2 := (Nat.mul_le_mul_left _ (by omega : N + c ≤ 2 * N)).trans_eq (by ring)
  have h0 : (2 * z + 1) ^ 2 < 4 * t := by
    have := Nat.pow_le_pow_left (show 2 * z + 1 ≤ 4 * N by dsimp [z]; omega) 2; rw [ht]; nlinarith
  have hblocks : 8 * S < 4 * t := by rw [ht]; omega
  have hbound : P = 512 * N ^ 4 := by rw [hP, ht]; ring
  have h1 := (ha.2.2 (P - c) (by omega)).1
  rw [h9 _ (by omega) (by omega), Nat.sub_add_cancel (by omega : c ≤ P)] at h1
  obtain ⟨i, j, hi, hij, hjbound, heq⟩ := h1
  rw [← Ico_succ_right_eq_Icc] at heq; change P = ∑ l ∈ Ico i (j + 1), a l at heq
  have hj : N ≤ j := by
    by_contra! h
    have : (∑ l ∈ Ico i (j + 1), a l) ≤ S := sum_le_sum_of_subset fun l hl => by simp only [mem_Ico] at hl ⊢; omega
    omega
  have h3 k (hk : N ≤ k) (hkj : k ≤ j + 1) : 2 * (∑ l ∈ Ico k (j + 1), a l) + (k + c - 1) * (k + c) = (j + c) * (j + c + 1) := by
    rw [sum_congr rfl fun l hl => h9 l (hk.trans (mem_Ico.1 hl).1) (by have := (mem_Ico.1 hl).2; omega), sum_Ico_add' (fun n : ℕ => n)]
    have := sum_range_add_sum_Ico (fun n : ℕ => n) (Nat.add_le_add_right hkj c)
    have hL0 := sum_range_id_mul_two (k + c); have hL1 := sum_range_id_mul_two (j + 1 + c)
    rw [show j + 1 + c - 1 = j + c by omega] at hL1; nlinarith only [this, hL0, hL1, show j + 1 + c = j + c + 1 by omega]
  by_cases hNi : N ≤ i
  · have hformula := h3 i hNi (by omega); rw [← heq] at hformula
    have h6 : (j + 1 - i) * (i + j + 2 * c) = 2 ^ (2 * m + 1 + 1) := by
      have h7 : 2 * P = 2 ^ (2 * m + 1 + 1) := by simp [P, pow_succ, mul_comm]
      rw [← h7]; nlinarith [congrArg (· * (i + j + 2 * c)) (by omega : j + 1 - i + i = j + 1), congrArg (· * (i + c)) (by omega : i + c - 1 + 1 = i + c)]
    obtain ⟨p, hp⟩ := even_divisor (d := j + 1 - i) (by omega) ⟨_, h6.symm⟩
    obtain ⟨q, hq⟩ := even_divisor (d := i + j + 2 * c) (by omega) ⟨_, h6.symm.trans (mul_comm _ _)⟩; omega
  · let A := ∑ l ∈ Ico i N, a l
    have hA : A ≤ S := sum_le_sum_of_subset fun l hl => by simp at hl ⊢; omega
    have hsplit : A + ∑ l ∈ Ico N (j + 1), a l = P := by
      dsimp [A]; rw [sum_Ico_consecutive _ (by omega : i ≤ N) (by omega : N ≤ j + 1)]; exact heq.symm
    have hformula := h3 N le_rfl (by omega)
    change 2 * (∑ l ∈ Ico N (j + 1), a l) + z * (N + c) = (j + c) * (j + c + 1) at hformula
    rw [show N + c = z + 1 by dsimp [z]; omega] at hformula
    have h8 : (4 * t) ^ 2 + (2 * z + 1) ^ 2 = (2 * (j + c) + 1) ^ 2 + 8 * A := by nlinarith only [hP, hsplit, hformula]
    rcases lt_or_gt_of_ne (show 4 * t ≠ 2 * (j + c) + 1 by omega) with hlt | hgt
    · have hs := Nat.pow_le_pow_left (show 4 * t + 1 ≤ 2 * (j + c) + 1 by omega) 2; nlinarith only [h8, hs, h0, hA, hblocks]
    · have hs := Nat.pow_le_pow_left (show 2 * (j + c) + 1 ≤ 4 * t - 1 by omega) 2
      nlinarith only [h8, hs, h0, hA, hblocks, congrArg (· * (4 * t - 1)) (show 4 * t - 1 + 1 = 4 * t by omega)]

private def T (k : ℕ) := 2^(4^(k+1)-3)

private lemma large (k) : k+4 ≤ 4^(k+1) := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ _ (k+1)]; omega

private lemma step (k) : T (k+1) = 512 * T k ^ 4 := by
  have := large k
  unfold T
  rw [pow_succ (4:ℕ) (k+1),← pow_mul,show 512 = 2^9 by decide,← pow_add]
  congr 1
  omega

private lemma excess {a : ℕ → ℕ} (ha : IsHofstadterSeq a) (k : ℕ) :
    k ≤ a (T k) - T k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have lo : k+1 < T k := by
      have := large k
      exact lt_of_le_of_lt (by omega) (Nat.lt_pow_self (n := 4^(k+1)-3) (by decide : 1 < 2))
    have ht : 2 ≤ T k := by omega
    by_contra! bad
    refine no_plateau ha (4^(k+1)-3) k ht (by change k ≤ T k; omega) ?_
    intro n l u
    change T k ≤ n at l
    change n ≤ 512*T k^4 at u
    rw [← step] at u
    have := erdos_423.variants.nondecreasing a ha (T k) n (by omega) l
    have := erdos_423.variants.nondecreasing a ha n (T (k+1)) (by omega) u
    have := ha.le_apply n (by omega)
    omega

theorem quantitative {a : ℕ → ℕ} (ha : IsHofstadterSeq a) {n : ℕ} (hn : 3 ≤ n) :
    log (log n) ≤ ((a n:ℝ)-n+2)*log 4 := by
  let k := a n - n
  have lt : n < T (k+1) := by
    by_contra! h
    have := (excess ha (k+1)).trans (erdos_423.variants.nondecreasing a ha _ _
      (by change 0 < T (k+1); unfold T; positivity) h)
    exact (Nat.lt_irrefl k) this
  have bound : (n:ℝ) ≤ 2^(4^(k+2)) := by
    exact_mod_cast lt.le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le _ 3))
  have np : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have ll := log_le_log (log_pos np) (log_le_log (zero_lt_one.trans np) bound)
  have pos : 0 < log 2 := log_pos (by norm_num)
  rw [log_pow,Nat.cast_pow,Nat.cast_ofNat,log_mul (by positivity) pos.ne',log_pow] at ll
  have aux : log (log 2) ≤ 0 := log_nonpos pos.le (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  rw [show (a n:ℝ) - n + 2 = ((k+2:ℕ):ℝ) by
    simp [k,Nat.cast_sub (ha.le_apply n (by omega))]]
  linarith

end OMA.Hofstadter

theorem OMA.solution : type_of% @Erdos423.erdos_423.variants.lower_bound := by
  intro a ha
  apply IsBigO.of_bound (3 * log 4)
  filter_upwards [eventually_ge_atTop 4] with n hn
  have h := erdos_423.variants.nondecreasing a ha 4 n (by decide) hn
  rw [erdos_423.test.a4 a ha] at h
  have e : (1:ℝ) ≤ (a n:ℝ)-n := le_sub_iff_add_le.mpr (by exact_mod_cast (show 1+n ≤ a n by omega))
  have l : 0 ≤ log (log n) := log_nonneg (by
    simpa using log_le_log (exp_pos 1) (exp_one_lt_three.le.trans
      (by exact_mod_cast (show 3 ≤ n by omega) : (3:ℝ) ≤ n)))
  rw [Real.norm_of_nonneg l,Real.norm_of_nonneg (by linarith)]
  nlinarith [OMA.Hofstadter.quantitative ha (show 3 ≤ n by omega),log_pos (by norm_num : (1:ℝ)<4)]
