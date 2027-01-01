import FormalConjectures.Wikipedia.CramerConjecture

-- Credit: @Qwert-ly

/-! Corrected sibling of CramerConjecture.cramer_conjecture.R4.
Sieve short intervals (x, x + C k^2] at the moving cube root so every
composite survivor is a semiprime and has Liouville sign +1 while primes
have sign -1. Replaces the false residue-class second moment in R4.H2
(which fails for primorial k due to phi(k)/k -> 0 concentration) with
the global signed-imbalance bound 4 T^2 <= M^2 + 8 k M, which still
forces 8 P > M whenever M >= 16 k. Both hypotheses remain open. -/

namespace OMA.R_CramerConjecture_cramer_conjecture_R5

open Finset Filter

private lemma composite_sign {n : ℕ} (hn : 1 < n) (hs : n < n.minFac ^ 3)
    (hc : ¬ n.Prime) : ((-1 : ℤ) ^ n.primeFactorsList.length) = 1 := by
  have hp := Nat.prod_primeFactorsList (show n ≠ 0 by omega)
  have bound : ∀ l : List ℕ, (∀ p ∈ l, n.minFac ≤ p) → n.minFac ^ l.length ≤ l.prod := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih =>
      intro h
      rw [List.length_cons, pow_succ', List.prod_cons]
      exact Nat.mul_le_mul (h p (by simp)) (ih fun q hq => h q (by simp [hq]))
  have hb := bound n.primeFactorsList fun p h =>
    Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList h).two_le
      (Nat.dvd_of_mem_primeFactorsList h)
  rw [hp] at hb
  have hl : n.primeFactorsList.length < 3 := by
    by_contra! h
    exact hs.not_ge ((Nat.pow_le_pow_right (Nat.minFac_prime (by omega : n ≠ 1)).pos h).trans hb)
  match he : n.primeFactorsList with
  | [] => norm_num
  | [p] =>
    have h := Nat.prime_of_mem_primeFactorsList (n := n) (p := p) (by simp [he])
    rw [he] at hp
    simp at hp
    exact (hc (hp ▸ h)).elim
  | [_, _] => norm_num
  | _ :: _ :: _ :: _ => simp [he] at hl; omega

private lemma many {x w k : ℕ} (hx : 1 ≤ x) (hk : 0 < k)
    (hm : 16 * k ≤ ((Ioc x (x + w)).filter (fun n => n < n.minFac ^ 3)).card)
    (he : 4 * (∑ n ∈ (Ioc x (x + w)).filter (fun n => n < n.minFac ^ 3),
        ((-1 : ℤ) ^ n.primeFactorsList.length)) ^ 2 ≤
      (((Ioc x (x + w)).filter (fun n => n < n.minFac ^ 3)).card : ℤ) ^ 2 +
        8 * k * ((Ioc x (x + w)).filter (fun n => n < n.minFac ^ 3)).card) :
    ((Ioc x (x + w)).filter (fun n => n < n.minFac ^ 3)).card <
      8 * (((Ioc x (x + w)).filter (fun n => n < n.minFac ^ 3)).filter Nat.Prime).card := by
  let S := (Ioc x (x + w)).filter (fun n => n < n.minFac ^ 3)
  have ht : ∑ n ∈ S, ((-1 : ℤ) ^ n.primeFactorsList.length) =
      (S.card : ℤ) - 2 * (S.filter Nat.Prime).card := by
    calc
      _ = ∑ n ∈ S, ((1 : ℤ) - 2 * (if n.Prime then 1 else 0)) := by
        apply sum_congr rfl
        intro n hn
        obtain ⟨hi, hs⟩ := mem_filter.mp hn
        by_cases hp : n.Prime
        · norm_num [Nat.primeFactorsList_prime hp, hp]
        · rw [composite_sign (hx.trans_lt (mem_Ioc.mp hi).1) hs hp, if_neg hp]
          norm_num
      _ = _ := by rw [sum_sub_distrib, ← mul_sum, sum_boole]; simp
  change 4 * (∑ n ∈ S, ((-1 : ℤ) ^ n.primeFactorsList.length)) ^ 2 ≤
    (S.card : ℤ) ^ 2 + 8 * k * S.card at he
  rw [ht] at he
  change 16 * k ≤ S.card at hm
  change S.card < 8 * (S.filter Nat.Prime).card
  by_contra! hb
  have h₁ : (0 : ℤ) < S.card := by omega
  have h₂ : 0 ≤ (S.card : ℤ) - 16 * k := by omega
  have h₃ : 0 ≤ (S.card : ℤ) - 8 * (S.filter Nat.Prime).card := by omega
  nlinarith [mul_nonneg h₁.le h₂, mul_nonneg h₁.le h₃,
    sq_nonneg ((S.filter Nat.Prime).card : ℤ)]

/-- A lower bound on the number of cube-root survivors at one fixed width. -/
def H1 : Prop :=
  ∃ A K : ℕ, ∀ k ≥ K, ∀ x : ℕ, 4 ^ k ≤ x → x < 4 ^ (k + 1) →
    16 * k ≤ ((Ioc x (x + (A * k ^ 2))).filter (fun n => n < n.minFac ^ 3)).card

/-- A global signed parity bound on cube-root survivors with a linear diagonal allowance. -/
def H2 : Prop :=
  ∀ A : ℕ, ∃ C ≥ A, ∃ K : ℕ, ∀ k ≥ K, ∀ x : ℕ, 4 ^ k ≤ x → x < 4 ^ (k + 1) →
    let S := (Ioc x (x + (C * k ^ 2))).filter (fun n => n < n.minFac ^ 3)
    4 * (∑ n ∈ S, ((-1 : ℤ) ^ n.primeFactorsList.length)) ^ 2 ≤
      (S.card : ℤ) ^ 2 + 8 * k * S.card

theorem main : H1 → H2 → type_of% @CramerConjecture.cramer_conjecture := by
  rintro ⟨A, K, lower⟩ upper
  obtain ⟨C, hC, L, bound⟩ := upper A
  have win : ∀ k ≥ K + L + 1, ∀ x : ℕ, 4 ^ k ≤ x → x < 4 ^ (k + 1) →
      ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + C * k ^ 2 := by
    intro k hk x hlow hhigh
    have hx : 1 ≤ x := (show 0 < (4 : ℕ) ^ k by positivity).trans_le hlow
    have sub : (Ioc x (x + (A * k ^ 2))).filter (fun n => n < n.minFac ^ 3) ⊆
        (Ioc x (x + (C * k ^ 2))).filter (fun n => n < n.minFac ^ 3) := by
      apply filter_subset_filter
      exact Ioc_subset_Ioc_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hC) _)
    have hm := (lower k (by omega) x hlow hhigh).trans (card_le_card sub)
    have hp := many hx (by omega : 0 < k) hm (bound k (by omega) x hlow hhigh)
    obtain ⟨p, hmem⟩ := card_pos.mp
      (show 0 < (((Ioc x (x + (C * k ^ 2))).filter (fun n => n < n.minFac ^ 3)).filter Nat.Prime).card by omega)
    obtain ⟨hs, prime⟩ := mem_filter.mp hmem
    exact ⟨p, prime, mem_Ioc.mp (mem_filter.mp hs).1⟩
  refine Asymptotics.IsBigO.of_bound (C : ℝ) ?_
  filter_upwards [eventually_ge_atTop (4 ^ (K + L + 1))] with n hn
  let p := Nat.nth Nat.Prime n
  let k := Nat.log 4 p
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hp : 4 ^ (K + L + 1) ≤ p := hn.trans (mono.id_le n)
  have hk : K + L + 1 ≤ k := Nat.le_log_of_pow_le (by decide) hp
  have hlo : 4 ^ k ≤ p := Nat.pow_log_le_self 4 (Nat.prime_nth_prime n).ne_zero
  obtain ⟨q, hq, hlt, hle⟩ := win k hk p hlo (Nat.lt_pow_succ_log_self (by decide) p)
  have next : Nat.nth Nat.Prime (n + 1) ≤ q := by
    have eq := Nat.nth_count (p := Nat.Prime) hq
    exact (mono.monotone (show n < Nat.count Nat.Prime q from
      mono.lt_iff_lt.mp (hlt.trans_eq eq.symm))).trans_eq eq
  have gap : primeGap n ≤ C * k ^ 2 := by
    unfold primeGap
    exact Nat.sub_le_iff_le_add.mpr ((next.trans hle).trans_eq (Nat.add_comm _ _))
  have logBound : (k : ℝ) ≤ Real.log p := by
    have four : 1 ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
      linarith [Real.log_two_gt_d9]
    have h := Real.log_le_log (show (0 : ℝ) < 4 ^ k by positivity)
      (show (4 : ℝ) ^ k ≤ p by exact_mod_cast hlo)
    rw [Real.log_pow] at h
    exact (le_mul_of_one_le_right (by positivity) four).trans h
  rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)]
  exact (show (primeGap n : ℝ) ≤ C * (k : ℝ) ^ 2 by exact_mod_cast gap).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) logBound 2) (by positivity))

end OMA.R_CramerConjecture_cramer_conjecture_R5
