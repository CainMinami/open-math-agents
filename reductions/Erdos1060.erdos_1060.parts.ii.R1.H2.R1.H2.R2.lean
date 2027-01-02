import OMAReductions.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R1
import Mathlib

-- Reduction Erdos1060.erdos_1060.parts.ii.R1.H2.R1.H2.R2 of step Erdos1060.erdos_1060.parts.ii.R1.H2.R1.H2
-- Credit: @Rahpaka

namespace OMA.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R1_H2_R2

-- Source: https://www.erdosproblems.com/1060
-- Project each solution to the set of small primes that divide it.
-- The number of solutions with any one projection is polylogarithmic,
-- with exponent depending only on d, even for a cutoff (log t)^(1/d).

open Finset Real
open scoped ArithmeticFunction.sigma BigOperators
open OMA.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.R1.H1.lean
-- Credit: @carterleffen, the next five lemmas, Apache-2.0.
lemma log_factorial_eq_sum (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE N, ((N.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1, hp.1⟩
  · intro p _
    simp

lemma div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [Nat.div_eq_of_lt h]
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
    simp only [mem_Ico, le_refl, true_and]
    have := Nat.log_pos hp.one_lt h
    omega
  have := Finset.single_le_sum (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this

lemma real_div_sub_one_le_nat_div (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

lemma log_factorial_le (N : ℕ) : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
  exact_mod_cast Nat.factorial_le_pow N

lemma sum_log_div_le_nat (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ Real.log N + Real.log 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.primesLE_zero, Finset.sum_empty, Nat.cast_zero, Real.log_zero, zero_add]
    exact Real.log_nonneg (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) ≤ Real.log (N.factorial : ℝ) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := real_div_sub_one_le_nat_div N p hpp.pos
      _ ≤ _ := by exact_mod_cast div_le_factorization_factorial hpp N
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ Nat.primesLE N, Real.log p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hf := log_factorial_le N
  rw [hsplit] at key
  have : (N : ℝ) * ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ N * (Real.log N + Real.log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr


-- Source: https://github.com/lefttosolve2/open-math-agents/pull/148233
-- Credit: @andrewleber, prime_count_log and the prime-block encoding below.
private theorem prime_count_log {t : ℕ} (ht : 0 < t) :
    (t.primeFactors.card : ℝ) ≤ 2 * Real.log t := by
  have hN : 2 ^ t.primeFactors.card ≤ t := calc
    _ = ∏ _p ∈ t.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ t.primeFactors, p :=
      Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ t := Nat.le_of_dvd ht t.prod_primeFactors_dvd
  have hr : (2 : ℝ) ^ t.primeFactors.card ≤ (t : ℝ) := by exact_mod_cast hN
  have hh := Real.log_le_log (by positivity) hr
  rw [Real.log_pow] at hh
  have h₂ : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg t.primeFactors.card : (0:ℝ) ≤ _)]


/-- The weight of a full prime power is at most twice the reciprocal
of its prime, independently of its exponent. -/
theorem block_weight {p : ℕ} (hp : p.Prime) (e : ℕ) :
    log (((σ 1 (p^e) : ℕ) : ℝ) / ((p^e : ℕ) : ℝ)) ≤ 2 / (p : ℝ) := by
  have hp2 : 2 ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have pp : (0 : ℝ) < p := by linarith
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  push_cast
  let S := ∑ i ∈ range (e + 1), (p : ℝ)^i
  have eq : S * (p - (1 : ℝ)) = (p : ℝ)^e * p - 1 := by
    rw [← pow_succ]
    exact geom_sum_mul _ _
  have pe : 0 < (p : ℝ)^e := by positivity
  have sp : 0 < S := by
    have q : 1 ≤ (p : ℝ)^e := one_le_pow₀ (by linarith)
    exact pos_of_mul_pos_left (by rw [eq]; nlinarith) (by linarith)
  apply (Real.log_le_sub_one_of_pos (div_pos sp pe)).trans
  calc
    _ ≤ (p : ℝ) / (p-1) - 1 := by
      apply sub_le_sub _ le_rfl
      rw [div_le_div_iff₀ pe (show 0 < (p : ℝ)-1 by linarith)]
      nlinarith
    _ = 1 / ((p : ℝ)-1) := by
      have ne : (p : ℝ)-1 ≠ 0 := by linarith
      field_simp
      ring
    _ ≤ _ := by rw [div_le_div_iff₀ (by linarith) pp]; linarith


/-- The primes in (x,x^d] cost at most 2(d+1), using Mertens
with weight log p. Those beyond x^d cost at most four in total. -/
theorem tail_weight (n x d : ℕ) (hn : 0 < n) (hx : 4 ≤ x)
    (large : log n ≤ (x : ℝ)^d) :
    (∑ p ∈ n.primeFactors, if x < p then (2 : ℝ) / p else 0) ≤ 2 * d + 6 := by
  have xr : 4 ≤ (x : ℝ) := by exact_mod_cast hx
  have lx : 0 < log (x : ℝ) := Real.log_pos (by linarith)
  have xd : 0 < (x : ℝ)^d := pow_pos (by linarith) _
  let f (p : ℕ) := if p ≤ x^d then log (p : ℝ) / p else 0
  have medium : ∑ p ∈ n.primeFactors, f p ≤ (d+1 : ℝ) * log (x : ℝ) := by
    unfold f
    rw [← Finset.sum_filter]
    have sub : n.primeFactors.filter (fun p => p ≤ x^d) ⊆ Nat.primesLE (x^d) := by
      intro p hp
      obtain ⟨h,h'⟩ := mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨h',Nat.prime_of_mem_primeFactors h⟩
    apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg sub ?_)
    · apply (sum_log_div_le_nat _).trans
      rw [Nat.cast_pow, Real.log_pow, add_mul, one_mul]
      exact add_le_add le_rfl (Real.log_le_log (by norm_num) xr)
    · intro p hp _
      have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le
      exact div_nonneg (Real.log_nonneg h1) (by positivity)
  have major (p : ℕ) (hp : p ∈ n.primeFactors) :
      (if x < p then (2 : ℝ) / p else 0) ≤ 2 * f p / log x + 2 / (x : ℝ)^d := by
    have pp : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    have pr : (0 : ℝ) < p := by linarith
    have nn : 0 ≤ f p := by
      unfold f
      split
      · exact div_nonneg (Real.log_pos pp).le pr.le
      · exact le_rfl
    split
    next h =>
      by_cases h' : p ≤ x^d
      · apply le_add_of_le_of_nonneg _ (by positivity)
        rw [le_div_iff₀ lx]
        simp only [f, if_pos h']
        have lp := Real.log_le_log (show 0 < (x : ℝ) by linarith)
          (show (x : ℝ) ≤ p by exact_mod_cast h.le)
        rw [div_mul_eq_mul_div, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by linarith) pr.le
      · apply le_add_of_nonneg_of_le (by positivity)
        exact div_le_div_of_nonneg_left (by norm_num) xd (by exact_mod_cast le_of_not_ge h')
    next => positivity
  apply (Finset.sum_le_sum major).trans
  rw [sum_add_distrib, ← sum_div, ← mul_sum, sum_const, nsmul_eq_mul]
  have lhs : 2 * (∑ p ∈ n.primeFactors, f p) / log x ≤ 2 * (d+1 : ℝ) := by
    rw [div_le_iff₀ lx]
    linarith
  have rhs : (n.primeFactors.card : ℝ) * (2 / (x : ℝ)^d) ≤ 4 := by
    rw [← mul_div_assoc, div_le_iff₀ xd]
    linarith [prime_count_log hn]
  linarith

/-- With one fixed trace the weighted distance is bounded by 2d+6.
Its nonzero values are twice the logs of integers. -/
theorem one_trace (n x d : ℕ) (hn : n ≠ 0) (hx : 4 ≤ x)
    (large : log n ≤ (x : ℝ)^d) (F : Finset ℕ)
    (hU : ∀ k ∈ F, k.Coprime (σ 1 k))
    (hE : ∀ k ∈ F, k * σ 1 k = n)
    (agree : ∀ k ∈ F, ∀ l ∈ F, k.primeFactors.filter (· ≤ x) =
      l.primeFactors.filter (· ≤ x)) :
    F.card ≤ (n.primeFactors.card + 1)^⌈exp (d+3 : ℝ)⌉₊ := by
  classical
  let I := ↥n.primeFactors
  let q : I → ℕ := fun p => p.val ^ n.factorization p
  let s : ↥F → Finset I := fun k => univ.filter fun p => p.val ∈ k.val.primeFactors
  have hq (i : I) : 0 < q i := pow_pos (Nat.prime_of_mem_primeFactors i.property).pos _
  have hc (i j : I) (hij : i ≠ j) : (q i).Coprime (q j) :=
    Nat.pairwise_coprime_pow_primeFactors_factorization hij
  have hval (k : ↥F) : (∏ i ∈ s k, q i) = k.val := by
    have he := hE k k.property
    have hk : k.val ≠ 0 := by intro hz; simp [hz] at he; exact hn he.symm
    have hkdiv : k.val ∣ n := ⟨_, he.symm⟩
    have hsub := Nat.primeFactors_mono hkdiv hn
    have hpow (i : ℕ) (hi : i ∈ k.val.primeFactors) :
        n.factorization i = k.val.factorization i := by
      rw [← he]
      exact Nat.factorization_eq_of_coprime_left (hU k k.property) (by simpa only [Nat.primeFactors, List.mem_toFinset] using hi)
    change (∏ i ∈ univ.filter (fun p : ↥n.primeFactors => p.val ∈ k.val.primeFactors),
        i.val ^ n.factorization i.val) = k.val
    rw [Finset.prod_filter]
    rw [Finset.prod_coe_sort n.primeFactors (fun i : ℕ => if i ∈ k.val.primeFactors then i ^ n.factorization i else 1)]
    rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
    conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hk]
    exact Finset.prod_congr rfl fun i hi => congrArg ((i : ℕ) ^ ·) (hpow i hi)
  let w : I → ℝ := fun i => Real.log ((σ 1 (q i) : ℝ) / q i)
  let L := Icc 2 ⌈exp (d+3 : ℝ)⌉₊
  have hL : ∀ m ∈ L, 2 ≤ m := fun _ h => (mem_Icc.mp h).1
  have hh := weighted_distance_bound (X := ↥F) (I := I) (D := ↥L)
    (fun k i => decide (i ∈ s k)) w (fun d => 2 * Real.log (d.val : ℝ))
    (fun d => (mul_pos (by norm_num) (Real.log_pos (show 1 < (d.val : ℝ) by
      exact_mod_cast (hL d d.property)))).ne')
    (by
      intro k l hkl
      have hv : (∏ i ∈ s k, q i) ≠ ∏ i ∈ s l, q i := by
        simpa [hval] using (Subtype.val_injective.ne hkl : k.val ≠ l.val)
      obtain ⟨m, hm, _, _, _, hd⟩ := profile_distance q hq hc (s k) (s l) hv (by
        simp only [hval, hE _ k.property, hE _ l.property])
      have dist : 2 * log m ≤ 2 * d + 6 := by
        rw [← hd]
        apply le_trans _ (tail_weight n x d (Nat.pos_of_ne_zero hn) hx large)
        rw [← Finset.sum_coe_sort n.primeFactors (fun p : ℕ =>
          if x < p then (2 : ℝ) / p else 0)]
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : x < i.val
        · rw [if_pos hi]
          split
          · positivity
          · exact block_weight (Nat.prime_of_mem_primeFactors i.property) _
        · have sm := le_of_not_gt hi
          have same : i ∈ s k ↔ i ∈ s l := by
            have heq := agree k k.property l l.property
            have hmem := Finset.ext_iff.mp heq i.val
            simpa [s, sm] using hmem
          simp [hi,same]
      have hi : (m : ℝ) ≤ exp (d+3 : ℝ) :=
        (Real.log_le_iff_le_exp (show (0:ℝ) < m by positivity)).mp (by linarith)
      have ml : m ∈ L :=
        mem_Icc.mpr ⟨hm, by exact_mod_cast hi.trans (Nat.le_ceil _)⟩
      exact ⟨⟨m, ml⟩, hd⟩)
  have le : L.card ≤ ⌈exp (d+3 : ℝ)⌉₊ := by
    simp only [L,Nat.card_Icc]
    omega
  have hh' : F.card ≤ (n.primeFactors.card + 1)^L.card := by simpa [I] using hh
  exact hh'.trans (Nat.pow_le_pow_right (by omega) le)

/-- Count the classes and their multiplicities separately. -/
theorem count_from_traces {n x a d : ℕ} (hn : 0 < n) (hx : 4 ≤ x)
    (large : log n ≤ (x : ℝ)^d)
    (small : let U := n.divisors.filter fun u => u * σ 1 u = n ∧ u.Coprime (σ 1 u)
             ((U.image fun u => u.primeFactors.filter (· ≤ x)).card : ℝ) ≤ (2 + log n)^a) :
    ((n.divisors.filter fun u => u * σ 1 u = n ∧ u.Coprime (σ 1 u)).card : ℝ)
      ≤ (2 + log n)^(2 * ⌈exp (d+3 : ℝ)⌉₊ + a) := by
  let U := n.divisors.filter fun u => u * σ 1 u = n ∧ u.Coprime (σ 1 u)
  let f := fun u : ℕ => u.primeFactors.filter (· ≤ x)
  let k := ⌈exp (d+3 : ℝ)⌉₊
  have bound : U.card ≤ (n.primeFactors.card + 1)^k * (U.image f).card := by
    apply Finset.card_le_mul_card_image_of_maps_to (f := f)
      (fun _ hu => Finset.mem_image_of_mem f hu)
    intro S _
    apply one_trace n x d hn.ne' hx large
    · intro u hu
      exact (mem_filter.mp (show u ∈ U from (mem_filter.mp hu).1)).2.2
    · intro u hu
      exact (mem_filter.mp (show u ∈ U from (mem_filter.mp hu).1)).2.1
    · intro u hu v hv
      exact (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
  have pos : 0 ≤ log n := Real.log_nonneg (by exact_mod_cast hn)
  have cnt : (n.primeFactors.card + 1 : ℝ) ≤ (2 + log n)^2 := by
    nlinarith [prime_count_log hn, sq_nonneg (log n)]
  have realBound : (U.card : ℝ) ≤ (n.primeFactors.card + 1 : ℝ)^k * (U.image f).card :=
    by exact_mod_cast bound
  rw [pow_add, pow_mul]
  exact realBound.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) cnt k) small
    (by positivity) (by positivity))

/-- Count only the distinct traces for odd exceptional targets.
The cutoff may grow as slowly as any fixed positive power of log t. -/
def H1 : Prop :=
  ∃ a d : ℕ, ∀ t : ℕ, 0 < t → Odd t →
    (Set.Nontrivial {m : ℕ | 2 ≤ m ∧ ∃ r : ℕ, r ∣ t ∧ r.Coprime (t/r) ∧
      m ∣ t/r ∧ Odd r ∧ σ 1 r = r*m^2}) →
    ∃ x : ℕ, 4 ≤ x ∧ log t ≤ (x : ℝ)^d ∧
      let U := t.divisors.filter fun u => u * σ 1 u = t ∧ u.Coprime (σ 1 u)
      ((U.image fun u => u.primeFactors.filter (· ≤ x)).card : ℝ) ≤ (2 + log t)^a

/-- Count only the distinct traces for even exceptional targets.
The cutoff may grow as slowly as any fixed positive power of log t. -/
def H2 : Prop :=
  ∃ a d : ℕ, ∀ t : ℕ, 0 < t → Even t →
    (Set.Nontrivial {m : ℕ | 2 ≤ m ∧ ∃ r : ℕ, r ∣ t ∧ r.Coprime (t/r) ∧
      m ∣ t/r ∧ Odd r ∧ σ 1 r = r*m^2}) →
    ∃ x : ℕ, 4 ≤ x ∧ log t ≤ (x : ℝ)^d ∧
      let U := t.divisors.filter fun u => u * σ 1 u = t ∧ u.Coprime (σ 1 u)
      ((U.image fun u => u.primeFactors.filter (· ≤ x)).card : ℝ) ≤ (2 + log t)^a

theorem main : H1 → H2 → OMA.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R1.H2 := by
  rintro ⟨a,d,odd⟩ ⟨b,e,even⟩
  refine ⟨max (2 * ⌈exp (d+3 : ℝ)⌉₊ + a) (2 * ⌈exp (e+3 : ℝ)⌉₊ + b), ?_⟩
  intro t ht exc
  have lo : 1 ≤ 2 + log t := by
    have pos := Real.log_nonneg (show 1 ≤ (t : ℝ) by exact_mod_cast ht)
    linarith
  rcases Nat.even_or_odd t with h|h
  · obtain ⟨x,hx,hg,hs⟩ := even t ht h exc
    exact (count_from_traces ht hx hg hs).trans (pow_le_pow_right₀ lo (le_max_right _ _))
  · obtain ⟨x,hx,hg,hs⟩ := odd t ht h exc
    exact (count_from_traces ht hx hg hs).trans (pow_le_pow_right₀ lo (le_max_left _ _))

end OMA.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R1_H2_R2
