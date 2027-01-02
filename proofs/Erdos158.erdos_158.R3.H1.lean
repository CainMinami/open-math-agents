import OMAReductions.R_Erdos158_erdos_158_R3

-- Credit: @ppleskov (Pavel Pleskov)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos158.erdos_158.R1.H1.lean

/-!
# Proof of `Erdos158.erdos_158.R3.H1`

Every infinite Sidon set `A ⊆ ℕ` satisfies `liminf |A ∩ [0, N)| / √N = 0`.

Suppose not, so there are `c > 0`, `N₀` with `|A ∩ [0, N)| ≥ c √N` for `N ≥ N₀`. Cut `[0, M D)` into
blocks of length `D` with counts `b_m`. The positive and negative differences inside the blocks are
pairwise distinct (Sidon), so `∑ b_m² ≤ 2 D + |A ∩ [0, M D)|`, and in particular
`|A ∩ [0, N)|² ≤ 3 N`. Take `K > 16 / c² + 1`, `D = N₀ + K^K`. Then `∑_{m < K^K} b_m² ≤ 4 D`, while
Cauchy-Schwarz on each scale `[K^j, K^(j+1))`, `j < K`, gives at least `c² D / 4`.
-/

namespace Erdos158R3H1Proof

open Filter Finset
open scoped Classical

private lemma sum_count (A : Set ℕ) (D M : ℕ) :
    ∑ m ∈ range M, Nat.count (fun k => m * D + k ∈ A) D = Nat.count (· ∈ A) (M * D) := by
  induction M <;> simp [sum_range_succ, add_one_mul, Nat.count_add, *]

private lemma sum_sq_le {A : Set ℕ} (hA : IsSidon A) (D M : ℕ) :
    ∑ m ∈ range M, Nat.count (fun k => m * D + k ∈ A) D ^ 2 ≤
      2 * D + Nat.count (· ∈ A) (M * D) := by
  let S m := {k ∈ range D | m * D + k ∈ A}
  have h : ((range M).sigma fun m => (S m).offDiag).card ≤ (Ioo (-D : ℤ) D).card := by
    refine card_le_card_of_injOn (fun s => (s.2.2 : ℤ) - s.2.1) (fun s hs => ?_)
      fun ⟨m, x, y⟩ hs ⟨n, u, v⟩ ht h => ?_
    · simp [S] at hs ⊢
      omega
    · simp [S] at hs ht h
      obtain ⟨h1, h2⟩ | ⟨h1, -⟩ := hA _ hs.2.2.1.2 _ ht.2.2.1.2 _ ht.2.1.2 _ hs.2.1.2 (by omega)
      · obtain rfl : n = m := by
          simpa [mul_comm _ D, Nat.mul_add_div (Nat.zero_lt_of_lt hs.2.1.1),
            Nat.div_eq_of_lt hs.2.1.1, Nat.div_eq_of_lt ht.2.1.1] using congrArg (· / D) h2
        simp
        omega
      · omega
  have h2 (m) : Nat.count (fun k => m * D + k ∈ A) D ^ 2 =
      (S m).offDiag.card + Nat.count (fun k => m * D + k ∈ A) D := by
    rw [Nat.count_eq_card_filter_range, offDiag_card, sq, Nat.sub_add_cancel (Nat.le_mul_self _)]
  simp only [h2, sum_add_distrib, sum_count]
  simp at h ⊢
  omega

end Erdos158R3H1Proof

open Filter Finset Erdos158R3H1Proof in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos158_erdos_158_R3.H1 := by
  intro A _ hA
  by_contra hne
  rw [liminf_eq] at hne
  obtain ⟨c, h, hc⟩ : ∃ c ∈ {a : ℝ | ∀ᶠ N : ℕ in atTop,
      a ≤ (A ∩ Set.Iio N).ncard * (N : ℝ) ^ (-1 / 2 : ℝ)}, 0 < c := by
    by_contra! h
    exact hne ((Real.sSup_nonpos h).antisymm (le_csSup ⟨0, h⟩ (.of_forall fun _ => by positivity)))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 h
  have hlow N (hN : N₀ ≤ N) (hN0 : 0 < N) : c ^ 2 * N ≤ (Nat.count (· ∈ A) N : ℝ) ^ 2 := by
    have h1 := hN₀ N hN
    rw [show A ∩ Set.Iio N = {k ∈ range N | k ∈ A} by ext; simp [and_comm], Set.ncard_coe_finset,
      ← Nat.count_eq_card_filter_range, neg_div, Real.rpow_neg N.cast_nonneg,
      ← Real.sqrt_eq_rpow, le_mul_inv_iff₀ (by positivity)] at h1
    simpa [mul_pow] using pow_le_pow_left₀ (by positivity) h1 2
  have hup N : Nat.count (· ∈ A) N ^ 2 ≤ 3 * N := by
    have h1 := sum_sq_le hA N 1
    have := Nat.count_le (p := (· ∈ A)) (n := N)
    simp at h1
    omega
  obtain ⟨K, hK⟩ := exists_nat_gt (16 / c ^ 2 + 1)
  have : 0 < 16 / c ^ 2 := by positivity
  have hK1 : 1 < K := Nat.one_lt_cast.1 (by linarith : (1 : ℝ) < K)
  have hKc : 16 < K * c ^ 2 := (div_lt_iff₀ (by positivity)).1 (by linarith)
  set D := N₀ + K ^ K with hD
  have hK0 : 0 < K ^ K := by positivity
  have hD0 : (0 : ℝ) < D := Nat.cast_pos.2 (by omega)
  have htot : ∑ m ∈ range (K ^ K), Nat.count (fun k => m * D + k ∈ A) D ^ 2 ≤ 4 * D := by
    have h1 := sum_sq_le hA D (K ^ K)
    have h2 : Nat.count (· ∈ A) (K ^ K * D) ≤ 2 * D := by
      have : K ^ K * D ≤ D * D := Nat.mul_le_mul_right _ (by omega)
      have := hup (K ^ K * D)
      nlinarith
    omega
  have hs (B : ℕ) (hB : 0 < B) : c ^ 2 * D / 4 ≤
      ∑ m ∈ Ico B (B * K), (Nat.count (fun k => m * D + k ∈ A) D : ℝ) ^ 2 := by
    have hle : B ≤ B * K := Nat.le_mul_of_pos_right _ (by omega)
    have hBK : 0 < B * K := by omega
    have h1 := sq_sum_le_card_mul_sum_sq (s := Ico B (B * K))
      (f := fun m => (Nat.count (fun k => m * D + k ∈ A) D : ℝ))
    rw [sum_Ico_eq_sub _ hle, ← Nat.cast_sum, ← Nat.cast_sum, sum_count, sum_count] at h1
    have hx : (Nat.count (· ∈ A) (B * D) : ℝ) ^ 2 ≤ 3 * (B * D) := by exact_mod_cast hup (B * D)
    have hy := hlow (B * K * D) (le_trans (by omega : N₀ ≤ D) (Nat.le_mul_of_pos_left D hBK))
      (Nat.mul_pos hBK (by omega))
    push_cast at hy
    have h2x : 2 * (Nat.count (· ∈ A) (B * D) : ℝ) ≤ Nat.count (· ∈ A) (B * K * D) := by
      have := mul_le_mul_of_nonneg_right hKc.le (show (0 : ℝ) ≤ B * D by positivity)
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 (by nlinarith)
    have hcard : ((Ico B (B * K)).card : ℝ) ≤ (B * K : ℕ) := Nat.cast_le.2 (by simp)
    refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 hBK)
    have := pow_le_pow_left₀ (by positivity) (show
      (Nat.count (· ∈ A) (B * K * D) : ℝ) / 2 ≤ Nat.count (· ∈ A) (B * K * D) -
        Nat.count (· ∈ A) (B * D) by linarith) 2
    have := mul_le_mul_of_nonneg_right hcard (sum_nonneg fun m (_ : m ∈ Ico B (B * K)) =>
      sq_nonneg (Nat.count (fun k => m * D + k ∈ A) D : ℝ))
    push_cast at this ⊢
    linarith
  have key (j : ℕ) : j * (c ^ 2 * D / 4) ≤
      ∑ m ∈ range (K ^ j), (Nat.count (fun k => m * D + k ∈ A) D : ℝ) ^ 2 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ K, ← sum_range_add_sum_Ico _ (Nat.le_mul_of_pos_right _ (by omega : 0 < K))]
      push_cast
      linarith [hs (K ^ j) (by positivity)]
  have h1 := (key K).trans (show _ ≤ (4 * D : ℝ) by exact_mod_cast htot)
  nlinarith [mul_lt_mul_of_pos_right hKc hD0]
