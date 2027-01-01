import OMAReductions.R_Erdos244_erdos_244_R1_H2_R1_H2_R1
import Mathlib

-- Reduction Erdos244.erdos_244.R1.H2.R1.H2.R1.H2.R1 of step Erdos244.erdos_244.R1.H2.R1.H2.R1.H2
-- Credit: @kumagi

/-!
Single-prime collision criterion for the Romanoff weight.
Expose the largest prime in each squarefree divisor. The smaller-prime
product costs O(log p). Primes above K cost at most a constant times
log(difference)/K, which is at most log C times that constant.
Even the primes with p ≤ K < p^e can be discarded for any fixed e,
at a multiplicative cost at most exp(3e).

The factorial lemmas through sum_log_div_le_nat are adapted from
@bigdegenenergy's sibling proof Erdos244.erdos_244.R1.H2.R1.H2.R1.H1.
We reserve the primes through 13 to absorb the additive log 4 loss
in that estimate and get the required product bound by induction.
-/

namespace OMA.R_Erdos244_erdos_244_R1_H2_R1_H2_R1_H2_R1

open Finset Real

/-- Pointwise linearization with an arbitrary prime cutoff. -/
def H1 : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ a b K e : ℕ, a ≠ b → 0 < K →
    let d := max a b - min a b
    (∏ p ∈ d.primeFactors with 2 < p, (1 + 1 / (p : ℝ))) ≤
      exp (3 * e) * (1 + A * (log d / K + ∑ p ∈ Nat.primesLE K with p^e ≤ K,
        if a % p = b % p then log p / p else 0))

/-- Open input. This tests only individual primes with p^e ≤ K
for some fixed e depending on the base, with no products of primes or simultaneous residue conditions. -/
def H2 : Prop :=
  ∀ C : ℝ, 1 < C → ∃ e : ℕ, 0 < e ∧ ∃ B : ℝ, 0 < B ∧ ∀ K : ℕ,
    (∑ p ∈ Nat.primesLE K with p^e ≤ K, log p / p *
      (∑ i ∈ range K, ∑ j ∈ range K,
        if ⌊C ^ i⌋₊ % p = ⌊C ^ j⌋₊ % p then (1 : ℝ) else 0)) ≤ B * (K : ℝ) ^ 2

theorem log_factorial_sum (N : ℕ) :
    log (N.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE N, ((N.factorial.factorization p : ℕ) : ℝ) * log p := by
  rw [log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1, hp.1⟩
  · intro p _
    simp

theorem valuation_lower {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [Nat.div_eq_of_lt h]
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
    simp only [mem_Ico, le_refl, true_and]
    have := Nat.log_pos hp.one_lt h
    omega
  have := single_le_sum (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this

theorem floor_lower (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

theorem log_factorial_upper (N : ℕ) : log (N.factorial : ℝ) ≤ N * log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← log_pow]
  apply log_le_log (by exact_mod_cast Nat.factorial_pos N)
  exact_mod_cast Nat.factorial_le_pow N

theorem sum_log_div_le_nat (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, log p / p ≤ log N + log 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.primesLE_zero, sum_empty, Nat.cast_zero, log_zero, zero_add]
    exact log_nonneg (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ Nat.primesLE N, log p * ((N : ℝ) / p - 1) ≤ log (N.factorial : ℝ) := by
    rw [log_factorial_sum]
    apply sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ log p := log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := floor_lower N p hpp.pos
      _ ≤ _ := by exact_mod_cast valuation_lower hpp N
  have hsplit : ∑ p ∈ Nat.primesLE N, log p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ Nat.primesLE N, log p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    ring
  have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hf := log_factorial_upper N
  rw [hsplit] at key
  have : (N : ℝ) * ∑ p ∈ Nat.primesLE N, log p / p ≤ N * (log N + log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

lemma reserve :
    log 4 + log 2 / 100 ≤ ∑ p ∈ ({2,3,5,7,11,13} : Finset ℕ), log p / p := by
  have e : log 4 = 2*log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num,log_pow]; norm_num
  have f (k n : ℕ) (h : 2^k ≤ n) : (k:ℝ) * log 2 ≤ log n := by
    rw [← log_pow]
    apply log_le_log (by positivity)
    exact_mod_cast h
  have h3 := f 1 3 (by decide)
  have h5 := f 2 5 (by decide)
  have h7 := f 2 7 (by decide)
  have h11 := f 3 11 (by decide)
  have h13 := f 3 13 (by decide)
  norm_num at h3 h5 h7 h11 h13 ⊢
  linarith [log_pos (by norm_num : (1:ℝ)<2)]

lemma nonneg_weight (p : ℕ) : 0 ≤ log p / p := by
  by_cases h : p = 0
  · simp [h]
  exact div_nonneg (log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)) (by positivity)

lemma budget (N : ℕ) (hN : 13 < N) (S : Finset ℕ) (sub : S ⊆ Nat.primesLE N) :
    log 2 / 100 + (∑ p ∈ S with 13 < p, log p / p) ≤ log N := by
  let T : Finset ℕ := {2,3,5,7,11,13}
  have small : T ⊆ Nat.primesLE 13 := by decide
  have dis : Disjoint T (S.filter (13 < ·)) := by
    apply disjoint_left.mpr
    intro p hp hn
    exact (not_lt_of_ge (Nat.mem_primesLE.mp (small hp)).1) (mem_filter.mp hn).2
  have inc : T ∪ S.filter (13 < ·) ⊆ Nat.primesLE N :=
    union_subset (small.trans (Nat.primesLE_mono hN.le)) ((filter_subset _ _).trans sub)
  have h := sum_le_sum_of_subset_of_nonneg inc (f := fun p : ℕ => log p / p)
    (fun p _ _ => nonneg_weight p)
  rw [sum_union dis] at h
  have r : log 4 + log 2 / 100 ≤ ∑ p ∈ T, log p / p := reserve
  linarith [sum_log_div_le_nat N]

lemma partial_product :
    ∃ A : ℝ, 0 < A ∧ ∀ N : ℕ, 2 ≤ N → ∀ S : Finset ℕ, S ⊆ Nat.primesLE N →
      (∏ p ∈ S, (1 + 1 / (p : ℝ))) ≤ A * log N := by
  let L := log 2 / 100
  have hl : 0 < L := div_pos (log_pos (by norm_num)) (by norm_num)
  let B := ∏ p ∈ Nat.primesLE 13, (1 + 1 / (p : ℝ))
  have b1 : 1 ≤ B := one_le_prod (fun _ _ => le_add_of_nonneg_right (by positivity))
  let A := B / L
  have ap : 0 < A := div_pos (by linarith) hl
  have base : A * L = B := div_mul_cancel₀ B hl.ne'
  have small (S : Finset ℕ) (h : S ⊆ Nat.primesLE 13) :
      (∏ p ∈ S, (1 + 1 / (p : ℝ))) ≤ A * L := by
    rw [base]
    exact prod_le_prod_of_subset_of_one_le h (fun _ _ => by positivity)
      (fun _ _ _ => le_add_of_nonneg_right (by positivity))
  have aux (S : Finset ℕ) (prime : ∀ p ∈ S, Nat.Prime p) :
      (∏ p ∈ S, (1 + 1 / (p : ℝ))) ≤
        A * (L + ∑ p ∈ S with 13 < p, log p / p) := by
    induction S using induction_on_max with
    | empty => simp [base,b1]
    | insert p S lt ih =>
      have hp := prime p (mem_insert_self ..)
      have sub : S ⊆ Nat.primesLE p := fun q hq =>
        Nat.mem_primesLE.mpr ⟨(lt q hq).le,prime q (mem_insert_of_mem hq)⟩
      have h := ih (fun q hq => prime q (mem_insert_of_mem hq))
      by_cases big : 13 < p
      · have gap := h.trans (mul_le_mul_of_nonneg_left (budget p big S sub) ap.le)
        have np : p ∉ S := fun he => (lt _ he).false
        rw [prod_insert np, filter_insert, if_pos big,
          sum_insert (by simp [np])]
        have t := div_le_div_of_nonneg_right gap (Nat.cast_nonneg p : (0:ℝ) ≤ p)
        simp only [div_eq_mul_inv] at h t ⊢
        linarith only [h,t]
      · apply (small (insert p S) ?_).trans
        · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
            (sum_nonneg fun q _ => nonneg_weight q)) ap.le
        · exact insert_subset (Nat.mem_primesLE.mpr ⟨le_of_not_gt big,hp⟩)
            (sub.trans (Nat.primesLE_mono (le_of_not_gt big)))
  refine ⟨A,ap,fun N hN S sub => ?_⟩
  by_cases big : 13 < N
  · exact (aux S (fun _ h => Nat.prime_of_mem_primesLE (sub h))).trans
      (mul_le_mul_of_nonneg_left (budget N big S sub) ap.le)
  · apply (small S (sub.trans (Nat.primesLE_mono (le_of_not_gt big)))).trans
    apply mul_le_mul_of_nonneg_left _ ap.le
    have h := log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ N by exact_mod_cast hN)
    unfold L
    linarith [log_pos (by norm_num : (1:ℝ) < 2)]

lemma linearize :
    ∃ A : ℝ, 0 < A ∧ ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) →
      (∏ p ∈ S, (1 + 1 / (p : ℝ))) ≤ 1 + A * ∑ p ∈ S, log p / p := by
  obtain ⟨A,ap,prod⟩ := partial_product
  refine ⟨A,ap,fun S prime => ?_⟩
  induction S using induction_on_max with
  | empty => simp
  | insert p S lt ih =>
    have hp := prime p (mem_insert_self ..)
    have sub : S ⊆ Nat.primesLE p := fun q hq =>
      Nat.mem_primesLE.mpr ⟨(lt q hq).le,prime q (mem_insert_of_mem hq)⟩
    have h := ih (fun q hq => prime q (mem_insert_of_mem hq))
    have gap := prod p hp.two_le S sub
    have np : p ∉ S := fun he => (lt _ he).false
    rw [prod_insert np,sum_insert np]
    have t := div_le_div_of_nonneg_right gap (Nat.cast_nonneg p : (0:ℝ) ≤ p)
    simp only [div_eq_mul_inv] at h t ⊢
    linarith only [h,t]

lemma log_radical (d : ℕ) (hd : 0 < d) :
    (∑ p ∈ d.primeFactors, log p) ≤ log d := by
  have pos (p : ℕ) (hp : p ∈ d.primeFactors) : (0:ℝ) < p := by
    exact_mod_cast Nat.pos_of_mem_primeFactors hp
  rw [← log_prod (f := fun p : ℕ => (p:ℝ)) (fun p h => (pos p h).ne')]
  apply log_le_log (prod_pos pos)
  rw [← Nat.cast_prod]
  exact_mod_cast Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d)

lemma tail (d K : ℕ) (hd : 0 < d) (hk : 0 < K) :
    (∑ p ∈ d.primeFactors with ¬ p ≤ K, log p / p) ≤ log d / K := by
  calc
    _ ≤ ∑ p ∈ d.primeFactors with ¬ p ≤ K, log p / K := by
      apply sum_le_sum
      intro p hp
      have h := (mem_filter.mp hp).2
      have pl := (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).one_lt.le
      exact div_le_div_of_nonneg_left (log_nonneg (by exact_mod_cast pl))
        (by positivity) (by exact_mod_cast (le_of_not_ge h))
    _ ≤ _ := by
      rw [← sum_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply le_trans _ (log_radical d hd)
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro p hp _
      exact log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)

/-- Intermediate primes incur bounded loss even if every residue coincides. -/
lemma middle (K e : ℕ) (S : Finset ℕ) (hs : S ⊆ Nat.primesLE K)
    (big : ∀ p ∈ S, K < p^e) :
    (∏ p ∈ S, (1 + 1 / (p : ℝ))) ≤ exp (3 * e) := by
  have he : (0:ℝ) ≤ e := by positivity
  rcases S.eq_empty_or_nonempty with em | ⟨q,hq⟩
  · rw [em,prod_empty]
    exact one_le_exp_iff.mpr (by positivity)
  have k2 : (2 : ℝ) ≤ K := by
    exact_mod_cast (Nat.prime_of_mem_primesLE (hs hq)).two_le.trans (Nat.mem_primesLE.mp (hs hq)).1
  have kl : 0 < log K := log_pos (by linarith)
  have lg : log 4 ≤ 2 * log K := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
    push_cast
    exact mul_le_mul_of_nonneg_left (log_le_log (by norm_num) k2) (by norm_num)
  have hsum : (∑ p ∈ S, 1 / (p:ℝ)) ≤ 3 * e := by
    apply le_of_mul_le_mul_left _ kl
    rw [mul_sum]
    calc
      _ ≤ ∑ p ∈ S, (e:ℝ) * (log p / p) := by
        apply sum_le_sum
        intro p hp
        have hh := log_le_log (by linarith : (0:ℝ)<K)
          (show (K:ℝ) ≤ (p:ℝ)^e by exact_mod_cast (big p hp).le)
        rw [log_pow] at hh
        rw [← mul_div_assoc, mul_one, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right hh (by positivity)
      _ ≤ (e:ℝ) * (log K + log 4) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          ((sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => nonneg_weight p)).trans
            (sum_log_div_le_nat K)) he
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left lg he]
  rw [← log_le_iff_le_exp (prod_pos (fun _ _ => by positivity)),
    log_prod (fun _ _ => by positivity)]
  apply le_trans _ hsum
  exact sum_le_sum fun p _ => by
    simpa using log_le_sub_one_of_pos (show (0:ℝ) < 1 + 1 / (p:ℝ) by positivity)

lemma cutoff (a b K e : ℕ) (hab : a ≠ b) (hk : 0 < K) :
    let d := max a b - min a b
    let S := d.primeFactors.filter (fun p => ¬ (p ≤ K ∧ K < p^e))
    (∑ p ∈ S, log p / p) ≤ log d / K +
      ∑ p ∈ Nat.primesLE K with p^e ≤ K, if a % p = b % p then log p / p else 0 := by
  intro d S
  have hd : 0 < d := by unfold d; omega
  have inc : S.filter (· ≤ K) ⊆
      ((Nat.primesLE K).filter (fun p => p^e ≤ K)).filter (fun p => a % p = b % p) := by
    intro p hp
    obtain ⟨ht,hk'⟩ := mem_filter.mp hp
    obtain ⟨h,nm⟩ := mem_filter.mp ht
    have sm : p^e ≤ K := le_of_not_gt fun hh => nm ⟨hk',hh⟩
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hk',Nat.prime_of_mem_primeFactors h⟩,sm⟩,?_⟩
    have dv := (Nat.mem_primeFactors.mp h).2.1
    unfold d at dv
    rcases le_total a b with ab | ba
    · rw [max_eq_right ab,min_eq_left ab] at dv
      exact (Nat.modEq_iff_dvd' ab).mpr dv
    · rw [max_eq_left ba,min_eq_right ba] at dv
      exact ((Nat.modEq_iff_dvd' ba).mpr dv).symm
  rw [← sum_filter_add_sum_filter_not S (· ≤ K), add_comm, ← sum_filter]
  have sub : S.filter (fun p => ¬ p ≤ K) ⊆ d.primeFactors.filter (fun p => ¬ p ≤ K) :=
    filter_subset_filter _ (filter_subset _ _)
  exact add_le_add ((sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => nonneg_weight p)).trans (tail d K hd hk))
    (sum_le_sum_of_subset_of_nonneg inc (fun p _ _ => nonneg_weight p))

theorem single_prime : H1 := by
  obtain ⟨A,ap,h⟩ := linearize
  refine ⟨A,ap,fun a b K e hab hk => ?_⟩
  intro d
  let F := d.primeFactors.filter (2 < ·)
  let mid (p : ℕ) := p ≤ K ∧ K < p^e
  let T := F.filter mid
  let S := F.filter (fun p => ¬ mid p)
  have sub : T ⊆ Nat.primesLE K := by
    intro p hp
    obtain ⟨hf,k,_⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨k,Nat.prime_of_mem_primeFactors (mem_filter.mp hf).1⟩
  rw [← prod_filter_mul_prod_filter_not F mid]
  apply mul_le_mul (middle K e T sub (fun _ hp => (mem_filter.mp hp).2.2)) _
    (prod_nonneg (fun _ _ => by positivity)) (exp_pos _).le
  apply (h S (fun p hp => Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_filter.mp hp).1).1)).trans
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ ap.le
  have inc : S ⊆ d.primeFactors.filter (fun p => ¬ mid p) :=
    filter_subset_filter _ (filter_subset _ _)
  exact (sum_le_sum_of_subset_of_nonneg inc (fun p _ _ => nonneg_weight p)).trans
    (cutoff a b K e hab hk)

lemma window (C : ℝ) (hc : 1 < C) {K i j : ℕ} (hi : i < K) (hj : j < K)
    (ne : ⌊C ^ i⌋₊ ≠ ⌊C ^ j⌋₊) :
    log (↑(max ⌊C ^ i⌋₊ ⌊C ^ j⌋₊ - min ⌊C ^ i⌋₊ ⌊C ^ j⌋₊) : ℝ) / K ≤ log C := by
  have cp : 0 < C := by linarith
  have k : 0 < K := by omega
  rw [div_le_iff₀ (by positivity : (0:ℝ) < K),mul_comm, ← log_pow]
  apply log_le_log
  · exact_mod_cast (show 0 < max ⌊C ^ i⌋₊ ⌊C ^ j⌋₊ - min ⌊C ^ i⌋₊ ⌊C ^ j⌋₊ by omega)
  · apply le_trans (Nat.cast_le.mpr (Nat.sub_le _ _))
    rw [Nat.cast_max]
    exact max_le ((Nat.floor_le (by positivity)).trans (pow_le_pow_right₀ hc.le hi.le))
      ((Nat.floor_le (by positivity)).trans (pow_le_pow_right₀ hc.le hj.le))

theorem main : H1 → H2 → OMA.R_Erdos244_erdos_244_R1_H2_R1_H2_R1.H2 := by
  rintro ⟨A,ap,estimate⟩ energy
  unfold OMA.R_Erdos244_erdos_244_R1_H2_R1_H2_R1.H2
  intro weight C hc
  obtain ⟨e,_,B,bp,bound⟩ := energy C hc
  have lp : 0 < log C := log_pos hc
  refine ⟨exp (3*e) * (1 + A * log C + A * B),by positivity,fun K => ?_⟩
  let x (i : ℕ) := ⌊C ^ i⌋₊
  let hit (p i j : ℕ) : ℝ := if x i % p = x j % p then 1 else 0
  let w (i j : ℕ) : ℝ := ∑ p ∈ Nat.primesLE K with p^e ≤ K, log p / p * hit p i j
  have point (i : ℕ) (hi : i ∈ range K) (j : ℕ) (hj : j ∈ range K) :
      weight (x i) (x j) ≤ exp (3*e) * (1 + A * log C + A * w i j) := by
    unfold weight
    split
    next h =>
      have hk : 0 < K := Nat.zero_lt_of_lt (mem_range.mp hi)
      apply (estimate _ _ K e h.1 hk).trans
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      rw [add_assoc, ← mul_add]
      apply add_le_add_right
      apply mul_le_mul_of_nonneg_left _ ap.le
      refine add_le_add (window C hc (mem_range.mp hi) (mem_range.mp hj) h.1) ?_
      exact le_of_eq (sum_congr rfl fun p _ => by simp [hit,mul_ite])
    next =>
      have hw : 0 ≤ w i j := sum_nonneg fun p _ =>
        mul_nonneg (nonneg_weight p) (by unfold hit; split <;> norm_num)
      positivity
  have total : (∑ i ∈ range K, ∑ j ∈ range K, w i j) ≤ B * (K:ℝ)^2 := by
    unfold w
    conv_lhs =>
      arg 2
      ext i
      rw [sum_comm]
    rw [sum_comm]
    simp_rw [← mul_sum]
    exact bound K
  calc
    _ ≤ ∑ i ∈ range K, ∑ j ∈ range K, exp (3*e) * (1 + A * log C + A * w i j) :=
      sum_le_sum fun i hi => sum_le_sum fun j hj => point i hi j hj
    _ = exp (3*e) * ((1 + A * log C) * (K:ℝ)^2 + A * ∑ i ∈ range K, ∑ j ∈ range K, w i j) := by
      simp_rw [← mul_sum]
      simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
      ring
    _ ≤ exp (3*e) * ((1 + A * log C) * (K:ℝ)^2 + A * (B * (K:ℝ)^2)) := by gcongr
    _ = _ := by ring

end OMA.R_Erdos244_erdos_244_R1_H2_R1_H2_R1_H2_R1

