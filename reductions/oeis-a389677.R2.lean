import OMAStatements.S_oeis_a389677

-- Reduction oeis-a389677.R2 of A389677: a(n) = A389676(n) - 2*prime(n).
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
A reduction of Pomerance's conjecture to two estimates on the prime-counting function.

For an integer slope d put D(d) = max (d π(x) − x) over 0 ≤ x ≤ 8 ^ d.
For all large d this finite maximum is the global one. Its first point of contact
is a prime p(n) with D(d) = d n − p(n). At that point the symmetric difference
is the sum of two nonnegative distances above the line, the left one positive.

For a fixed shift t, sample d = m, 2m, ..., Nm. H1 is a lower bound for the
frequency of D(d) ≡ t modulo a single large prime dividing m. H2 is an upper
bound for the same residue modulo a product of two such primes. The sample
length may depend on the stride, and the stride threshold on the modulus.
Both estimates remain open.

The second moment and the divergence of the prime reciprocal sum produce a
common d covering every t from 1 through b−1. Such a t cannot be a left
distance, since the prime at the left endpoint would be divisible by the
covering prime. A separate estimate deals with small endpoints.

The supporting line argument goes back to C. Pomerance, The prime number
graph, Math. Comp. 33 (1979), 399–408. Thanks to @hafidh561 for the board
suggestion to use minimizers of p(k) − d k.
-/

namespace OMA.R_oeis_a389677_R2

open Filter Finset
open OMA.S_oeis_a389677

/-- A one-prime lower estimate for a fixed positive residue of the maximal deficit.
The slopes tested have a fixed stride divisible by the modulus. -/
def H1 : Prop :=
  ∀ t : ℕ, 0 < t → ∀ ε : ℝ, 0 < ε → ∃ L : ℕ,
    ∀ q : ℕ, L ≤ q → q.Prime → ∀ᶠ m : ℕ in atTop, q ∣ m → ∀ᶠ N : ℕ in atTop,
      (1 - ε) * N * (1 / (q : ℝ)) ≤
        ∑ j ∈ range N,
          if ((range (8 ^ (m * (j + 1)) + 1)).sup fun y => m * (j + 1) * Nat.primeCounting y - y) % q = t
          then (1 : ℝ) else 0

/-- The corresponding upper estimate at a product of two distinct large primes. -/
def H2 : Prop :=
  ∀ t : ℕ, 0 < t → ∀ ε : ℝ, 0 < ε → ∃ L : ℕ,
    ∀ q r : ℕ, L ≤ q → L ≤ r → q.Prime → r.Prime → q ≠ r →
      ∀ᶠ m : ℕ in atTop, q * r ∣ m → ∀ᶠ N : ℕ in atTop,
        (∑ j ∈ range N,
          if ((range (8 ^ (m * (j + 1)) + 1)).sup fun y => m * (j + 1) * Nat.primeCounting y - y) % (q * r) = t
          then (1 : ℝ) else 0) ≤ (1 + ε) * N * (1 / (q : ℝ)) * (1 / (r : ℝ))

lemma margin_of_pairs {n : ℕ} (hn : 2 ≤ n) {B : ℤ}
    (h : ∀ i : ℕ, 0 < i → i < n →
      B ≤ (prime (n - i) : ℤ) + prime (n + i) - 2 * prime n) : B ≤ a n := by
  have hex : {s : ℕ | ∃ i : ℕ, 0 < i ∧ i < n ∧
      s = prime (n - i) + prime (n + i)}.Nonempty :=
    ⟨_, 1, by omega, by omega, rfl⟩
  obtain ⟨i, hi, hi', he⟩ := Nat.sInf_mem hex
  unfold a nearbyPrimeSum
  rw [he, Nat.cast_add]
  exact h i hi hi'

lemma count_prime_eq {k : ℕ} (hk : 1 ≤ k) : Nat.primeCounting (prime k) = k := by
  rw [Nat.primeCounting_eq_primeCounting'_succ]
  unfold Nat.primeCounting' prime
  rw [Nat.count_succ, if_pos (Nat.prime_nth_prime _),
    Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
  omega

/-- For all large x, the same prime-counting bound works for every d with 8 ^ d < x. -/
lemma counting_tail :
    ∀ᶠ x : ℕ in atTop, ∀ d : ℕ, 8 ^ d < x → d * Nat.primeCounting x ≤ x := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (Real.log_pos (show (1:ℝ) < 2 by norm_num)))
  filter_upwards [h] with x hπ
  intro d hd
  rw [Nat.floor_natCast] at hπ
  have he : Real.log 4 + Real.log 2 = Real.log 8 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [he] at hπ
  have hl := Real.log_lt_log (show 0 < (8:ℝ)^d by positivity)
    (show (8 : ℝ)^d < x by exact_mod_cast hd)
  rw [Real.log_pow] at hl
  have hlog : 0 < Real.log x := lt_of_le_of_lt (by positivity) hl
  have ha := (le_div_iff₀ hlog).mp hπ
  have hb := mul_le_mul_of_nonneg_left hl.le (Nat.cast_nonneg (α := ℝ) (Nat.primeCounting x))
  have hc : (d : ℝ) * Nat.primeCounting x ≤ (x : ℝ) := by
    apply le_of_mul_le_mul_right _ (show 0 < Real.log 8 by positivity)
    linarith only [ha, hb]
  exact_mod_cast hc

lemma prime_superlinear (d : ℕ) : ∀ᶠ k in atTop, d * k ≤ prime k := by
  obtain ⟨X, hx⟩ := eventually_atTop.mp counting_tail
  filter_upwards [eventually_ge_atTop X, eventually_gt_atTop (8 ^ d)] with k hk ht
  have hp : k - 1 + 2 ≤ prime k := Nat.add_two_le_nth_prime _
  have hu := hx (prime k) (by omega) d (by omega)
  rwa [count_prime_eq (lt_of_le_of_lt (Nat.zero_le _) ht)] at hu

/-- Choose the earliest minimizer, so there is strict separation to the left even for ties. -/
lemma first_support (d : ℕ) :
    ∃ n : ℕ,
      (∀ k : ℕ, (prime n : ℤ) - d * (n : ℤ) ≤ (prime k : ℤ) - d * (k : ℤ)) ∧
      (∀ k : ℕ, k < n → (prime n : ℤ) - d * (n : ℤ) < (prime k : ℤ) - d * (k : ℤ)) := by
  classical
  let f : ℕ → ℤ := fun k => prime k - (d : ℤ) * k
  obtain ⟨K, hK⟩ := eventually_atTop.1 (prime_superlinear d)
  have hb : BddBelow (Set.range f) := by
    refine ⟨-(d : ℤ) * K, ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp [f]
    by_cases h : K ≤ k
    · have ht : (d : ℤ) * k ≤ prime k := by exact_mod_cast hK k h
      rw [neg_mul]
      have : 0 ≤ (d : ℤ) * K := by positivity
      omega
    · have ht := Nat.mul_le_mul_left d (le_of_not_ge h)
      have hs : (d : ℤ) * k ≤ (d : ℤ) * K := by exact_mod_cast ht
      rw [neg_mul]
      omega
  have hm : ∃ k, f k = sInf (Set.range f) := Int.csInf_mem (Set.range_nonempty f) hb
  refine ⟨Nat.find hm, ?_, ?_⟩
  · intro k
    exact (Nat.find_spec hm).le.trans (csInf_le hb (Set.mem_range_self k))
  · intro k hk
    change f (Nat.find hm) < f k
    rw [Nat.find_spec hm]
    exact lt_of_le_of_ne (csInf_le hb (Set.mem_range_self k)) (Ne.symm (Nat.find_min hm hk))

/-- Comparison with K+1 puts every index at most K above the low band. -/
lemma small_index_excess {d n K b : ℕ} (hd : prime (K + 1) + b ≤ d)
    (hm : ∀ k : ℕ, (prime n : ℤ) - d * (n : ℤ) ≤ (prime k : ℤ) - d * (k : ℤ))
    (k : ℕ) (hk : k ≤ K) :
    (prime n : ℤ) - d * (n : ℤ) + b ≤ (prime k : ℤ) - d * (k : ℤ) := by
  have hs := hm (K + 1)
  push_cast at hs
  have ht : (d : ℤ) * k ≤ (d : ℤ) * K := by exact_mod_cast Nat.mul_le_mul_left d hk
  have hdp : (prime (K + 1) : ℤ) + b ≤ d := by exact_mod_cast hd
  linarith only [hs, ht, hdp, Int.natCast_nonneg (prime k)]

/-- A left excess t would give p(k) = p(n) + t modulo every divisor of d. -/
lemma exclude_small_shifts {d n K b : ℕ} (hd : prime (K + 1) + b ≤ d)
    (hm : ∀ k : ℕ, (prime n : ℤ) - d * (n : ℤ) ≤ (prime k : ℤ) - d * (k : ℤ))
    (hf : ∀ k : ℕ, k < n → (prime n : ℤ) - d * (n : ℤ) < (prime k : ℤ) - d * (k : ℤ))
    (hs : ∀ t : ℕ, 0 < t → t < b →
      ∃ q : ℕ, 1 < q ∧ q ≤ K ∧ q ∣ d ∧ q ∣ prime n + t)
    (k : ℕ) (hk : k < n) :
    (prime n : ℤ) - d * (n : ℤ) + b ≤ (prime k : ℤ) - d * (k : ℤ) := by
  by_cases h : k ≤ K
  · exact small_index_excess hd hm k h
  by_contra! he
  have hpos := hf k hk
  let t : ℕ := ((prime k : ℤ) - d * (k : ℤ) - (prime n - d * (n : ℤ))).toNat
  have ht : (t : ℤ) = (prime k : ℤ) - d * (k : ℤ) - (prime n - d * (n : ℤ)) :=
    Int.toNat_of_nonneg (by omega)
  obtain ⟨q, hq, hK, hqd, hqn⟩ := hs t (by omega) (by omega)
  have heq : prime n + t + d * k = prime k + d * n := by
    zify
    linarith only [ht]
  have hqk : q ∣ prime k := by
    have hh : q ∣ prime k + d * n := heq ▸ dvd_add hqn (dvd_mul_of_dvd_left hqd k)
    exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hqd n)).mpr hh
  have hp : Nat.Prime (prime k) := Nat.prime_nth_prime _
  have hle : k - 1 + 2 ≤ prime k := Nat.add_two_le_nth_prime _
  rcases hp.eq_one_or_self_of_dvd q hqk with h1 | h2 <;> omega

lemma margin_at_contact {d n K b : ℕ} (hn : 2 ≤ n) (hd : prime (K + 1) + b ≤ d)
    (hm : ∀ k : ℕ, (prime n : ℤ) - d * (n : ℤ) ≤ (prime k : ℤ) - d * (k : ℤ))
    (hf : ∀ k : ℕ, k < n → (prime n : ℤ) - d * (n : ℤ) < (prime k : ℤ) - d * (k : ℤ))
    (hs : ∀ t : ℕ, 0 < t → t < b →
      ∃ q : ℕ, 1 < q ∧ q ≤ K ∧ q ∣ d ∧ q ∣ prime n + t) : (b : ℤ) ≤ a n := by
  apply margin_of_pairs hn
  intro i hi hi'
  have hl := exclude_small_shifts hd hm hf hs (n-i) (by omega)
  have hr := hm (n+i)
  rw [Nat.cast_sub hi'.le] at hl
  rw [Nat.cast_add] at hr
  linarith only [hl, hr]

lemma late_contact {d n N : ℕ} (hd : prime (N+1) < d)
    (hm : ∀ k : ℕ, (prime n : ℤ) - d * (n : ℤ) ≤ (prime k : ℤ) - d * (k : ℤ)) :
    N < n := by
  by_contra! he
  have hu := small_index_excess (b := 1) hd hm n he
  omega

/-- The unconditional level two follows by choosing even slopes and using oddness. -/
lemma level_two : ∃ᶠ n in atTop, (2 : ℤ) ≤ a n := by
  rw [frequently_atTop]
  intro N
  let d := 2 * (prime (N+1) + prime 3 + 2)
  have hd : prime (N+1) < d := by unfold d; omega
  have hd' : prime (2+1) + 2 ≤ d := by change prime 3 + 2 ≤ d; unfold d; omega
  obtain ⟨n, hm, hf⟩ := first_support d
  have hn : 2 < n := late_contact (N := 2) (by omega) hm
  refine ⟨n, (late_contact hd hm).le, ?_⟩
  change ((2 : ℕ) : ℤ) ≤ a n
  apply margin_at_contact hn.le hd' hm hf
  intro t ht ht'
  have hp : Nat.Prime (prime n) := Nat.prime_nth_prime _
  have hg : n - 1 + 2 ≤ prime n := Nat.add_two_le_nth_prime _
  have ho := hp.eq_two_or_odd
  exact ⟨2, by omega, le_rfl, dvd_mul_right _ _, by omega⟩

/-- Evaluate the finite maximum of d π(x) − x at a supporting prime. -/
lemma capped_contact {n d : ℕ} (hd : prime 1 < d)
    (ht : ∀ x : ℕ, 8 ^ d < x → d * Nat.primeCounting x ≤ x)
    (hm : ∀ k : ℕ, (prime n : ℤ) - d * (n : ℤ) ≤ (prime k : ℤ) - d * (k : ℤ)) :
    ((Finset.range (8 ^ d + 1)).sup fun x => d * Nat.primeCounting x - x) + prime n = d * n := by
  have hn := hm 1
  simp only [Nat.cast_one, mul_one] at hn
  have hd' : (prime 1 : ℤ) < d := by exact_mod_cast hd
  have h : prime n < d * n := by
    zify
    linarith
  have hn' : 1 ≤ n := Nat.pos_of_ne_zero (by intro he; simp [he] at h)
  have hpc := count_prime_eq hn'
  have hpn : prime n ≤ 8 ^ d := by
    by_contra! hgt
    have hle := ht (prime n) hgt
    rw [hpc] at hle
    omega
  have he : ((Finset.range (8 ^ d + 1)).sup fun x => d * Nat.primeCounting x - x) =
      d * n - prime n := by
    apply le_antisymm
    · apply Finset.sup_le
      intro x _
      by_cases hz : Nat.primeCounting x = 0
      · simp [hz]
      let k := Nat.primeCounting x
      have hpk : prime k ≤ x := by
        have hk : k - 1 < Nat.primeCounting x := by unfold k; omega
        rw [Nat.primeCounting_eq_primeCounting'_succ] at hk
        exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count (p := Nat.Prime) hk)
      have hdx : d * k - prime k ≤ d * n - prime n := by
        rw [Nat.sub_le_iff_le_add]
        zify [h.le]
        linarith only [hm k]
      exact le_trans (Nat.sub_le_sub_left hpk (d * k)) hdx
    · have hbot := Finset.le_sup (f := fun x => d * Nat.primeCounting x - x)
        (Finset.mem_range.mpr (show prime n < 8 ^ d + 1 by omega))
      simpa only [hpc] using hbot
  rw [he, Nat.sub_add_cancel h.le]

lemma dual_shift {n d q t : ℕ} (hd : prime 1 < d)
    (ht : ∀ x : ℕ, 8 ^ d < x → d * Nat.primeCounting x ≤ x)
    (hm : ∀ k : ℕ, (prime n : ℤ) - d * (n : ℤ) ≤ (prime k : ℤ) - d * (k : ℤ))
    (hq : q ∣ d) (he : ((Finset.range (8 ^ d + 1)).sup fun x => d * Nat.primeCounting x - x) % q = t) : q ∣ prime n + t := by
  let D := (Finset.range (8 ^ d + 1)).sup fun x => d * Nat.primeCounting x - x
  have ha : q ∣ prime n + D := by
    rw [add_comm, show D + prime n = d * n from capped_contact hd ht hm]
    exact dvd_mul_of_dvd_left hq n
  have hb : prime n + D = prime n + t + q * (D / q) := by
    rw [← he, add_assoc, Nat.mod_add_div]
  rw [hb] at ha
  exact (Nat.dvd_add_iff_left (dvd_mul_right _ _)).mpr ha

lemma many_primes_after (L : ℕ) (A : ℝ) :
    ∃ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ L ≤ q) ∧ A < ∑ q ∈ S, (1 : ℝ) / q := by
  let g : ℕ → ℝ := {p : ℕ | p.Prime}.indicator fun n => 1 / (n : ℝ)
  have hg : ∀ n, 0 ≤ g n := by
    intro n
    simp only [g, Set.indicator_apply]
    split <;> positivity
  have ht : Tendsto (fun n => ∑ i ∈ range n, g i) atTop atTop :=
    not_not.mp (mt (summable_iff_not_tendsto_nat_atTop_of_nonneg hg).mpr
      not_summable_one_div_on_primes)
  obtain ⟨n, hn, hsum⟩ :=
    ((eventually_ge_atTop L).and (ht.eventually (eventually_gt_atTop
      (A + ∑ i ∈ range L, g i)))).exists
  let S : Finset ℕ := Finset.range n \ Finset.range L
  refine ⟨S.filter Nat.Prime, ?_, ?_⟩
  · intro q hq
    obtain ⟨hs, hp⟩ := Finset.mem_filter.mp hq
    exact ⟨hp, le_of_not_gt fun hh => (Finset.mem_sdiff.mp hs).2 (Finset.mem_range.mpr hh)⟩
  · have he := sum_sdiff (f := g) (range_mono hn)
    have hgt : A < ∑ i ∈ S, g i := by
      exact lt_of_add_lt_add_right (he.symm ▸ hsum : A + (∑ i ∈ range L, g i) < (∑ i ∈ S, g i) + ∑ i ∈ range L, g i)
    simpa only [sum_filter, g, Set.indicator_apply, Set.mem_ofPred_eq] using hgt

/-- Expand X(X−1) into off-diagonal pairs of distinct hits. -/
lemma factorial_second_moment (S : Finset ℕ) (N : ℕ) (x : ℕ → ℕ → ℝ)
    (hx : ∀ j q, x j q = 0 ∨ x j q = 1) {C : ℝ} (hc : 0 ≤ C)
    (hu : ∀ q ∈ S, ∀ r ∈ S, q ≠ r →
      ∑ j ∈ range N, x j q * x j r ≤ C * (1 / (q : ℝ)) * (1 / (r : ℝ))) :
    ∑ j ∈ range N, ((∑ q ∈ S, x j q) ^ 2 - ∑ q ∈ S, x j q) ≤
      C * (∑ q ∈ S, 1 / (q : ℝ)) ^ 2 := by
  have he (j : ℕ) :
      (∑ q ∈ S, x j q) ^ 2 - ∑ q ∈ S, x j q =
        ∑ q ∈ S, ∑ r ∈ S.erase q, x j q * x j r := by
    rw [sq, sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro q hq
    rw [mul_sum, ← S.sum_erase_add (fun r => x j q * x j r) hq]
    rcases hx j q with h | h <;> simp [h]
  simp_rw [he]
  rw [sum_comm, sq, ← mul_assoc, mul_sum S _ C, sum_mul]
  apply sum_le_sum
  intro q hq
  rw [sum_comm, mul_sum]
  refine le_trans (sum_le_sum fun r hr =>
    hu q hq r (mem_of_mem_erase hr) (ne_of_mem_erase hr).symm) ?_
  exact sum_le_sum_of_subset_of_nonneg (erase_subset q S) (by intros; positivity)

/-- Center the hit count at the reciprocal sum A. Only the lower first moment is needed. -/
lemma one_shift_variance (S : Finset ℕ) (N : ℕ) (x : ℕ → ℕ → ℝ)
    (hx : ∀ j q, x j q = 0 ∨ x j q = 1)
    {A ε : ℝ} (hA : (∑ q ∈ S, 1 / (q : ℝ)) = A) (ha : 1 ≤ A) (he : 0 ≤ ε)
    (hl : ∀ q ∈ S, (1 - ε) * N * (1 / (q : ℝ)) ≤ ∑ j ∈ range N, x j q)
    (hu : ∀ q ∈ S, ∀ r ∈ S, q ≠ r →
      ∑ j ∈ range N, x j q * x j r ≤ (1 + ε) * N * (1 / (q : ℝ)) * (1 / (r : ℝ))) :
    ∑ j ∈ range N, ((∑ q ∈ S, x j q) - A) ^ 2 ≤ (A + 3 * ε * A ^ 2) * N := by
  have hl' := sum_le_sum hl
  rw [← mul_sum, hA, sum_comm] at hl'
  have hu' := factorial_second_moment S N x hx (C := (1 + ε) * N) (by positivity) hu
  rw [hA] at hu'
  have heq (z : ℝ) : (z - A) ^ 2 = z ^ 2 - z - (2*A - 1)*z + A ^ 2 := by ring
  simp_rw [heq, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range,
    nsmul_eq_mul]
  rw [sum_sub_distrib] at hu'
  have hlin := mul_le_mul_of_nonneg_left hl' (show 0 ≤ 2*A-1 by linarith)
  have hpos : 0 ≤ ε * N * A := by
    have : 0 ≤ A := by linarith
    positivity
  linarith only [hu', hlin, hpos]

/-- Missing a shift costs A² in squared error. Summing over all shifts leaves a good sample. -/
lemma simultaneous (T S : Finset ℕ) (N : ℕ) (hN : 0 < N) (x : ℕ → ℕ → ℕ → ℝ)
    (hx : ∀ t j q, x t j q = 0 ∨ x t j q = 1)
    {A ε : ℝ} (hA : (∑ q ∈ S, 1 / (q : ℝ)) = A) (ha : 4 * ((T.card : ℝ) + 1) < A)
    (he : 0 ≤ ε) (he' : 8 * (T.card : ℝ) * ε ≤ 1)
    (hl : ∀ t ∈ T, ∀ q ∈ S, (1 - ε) * N * (1 / (q : ℝ)) ≤ ∑ j ∈ range N, x t j q)
    (hu : ∀ t ∈ T, ∀ q ∈ S, ∀ r ∈ S, q ≠ r →
      ∑ j ∈ range N, x t j q * x t j r ≤ (1 + ε) * N * (1 / (q : ℝ)) * (1 / (r : ℝ))) :
    ∃ j ∈ range N, ∀ t ∈ T, ∃ q ∈ S, x t j q = 1 := by
  have ht : 0 ≤ (T.card : ℝ) := by positivity
  have ha' : 1 ≤ A := by linarith
  have hsmall : (T.card : ℝ) * (A + 3 * ε * A ^ 2) < A ^ 2 := by
    have h0 : 0 < A := by linarith
    have h1 := mul_le_mul_of_nonneg_right he' (sq_nonneg A)
    have h2 := mul_lt_mul_of_pos_right ha h0
    linarith only [h1, h2, h0, sq_nonneg A]
  have hsum := sum_le_sum fun t ht' =>
    one_shift_variance S N (x t) (hx t) hA ha' he (hl t ht') (hu t ht')
  rw [sum_comm, sum_const, nsmul_eq_mul, ← mul_assoc] at hsum
  by_contra! hnone
  have hbad : ∀ j ∈ range N, A^2 ≤ ∑ t ∈ T, ((∑ q ∈ S, x t j q) - A)^2 := by
    intro j hj
    obtain ⟨t, ht', hmiss⟩ := hnone j hj
    have hz : ∑ q ∈ S, x t j q = 0 := sum_eq_zero fun q hq => (hx t j q).resolve_right (hmiss q hq)
    have hi := single_le_sum (f := fun u => ((∑ q ∈ S, x u j q) - A)^2)
      (fun _ _ => sq_nonneg _) ht'
    simpa only [hz, zero_sub, neg_sq] using hi
  have hh := (sum_le_sum hbad).trans hsum
  rw [sum_const, nsmul_eq_mul, card_range, mul_comm] at hh
  exact (mul_lt_mul_of_pos_right hsmall (by exact_mod_cast hN : 0 < (N : ℝ))).not_ge hh

lemma residue_product {q r t z : ℕ} (hc : q.Coprime r) (hq : t < q) (hr : t < r) :
    (if z % q = t then (1 : ℝ) else 0) * (if z % r = t then (1 : ℝ) else 0) =
      if z % (q * r) = t then (1 : ℝ) else 0 := by
  have ht : t < q * r := lt_of_lt_of_le hq (Nat.le_mul_of_pos_right q (by omega))
  have hiff := Nat.modEq_and_modEq_iff_modEq_mul (a := z) (b := t) hc
  unfold Nat.ModEq at hiff
  rw [Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt ht] at hiff
  split_ifs <;> norm_num <;> tauto

lemma common_threshold (h1 : H1) (h2 : H2) (b : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ L : ℕ, b ≤ L ∧ ∀ t ∈ Ico 1 b,
      (∀ q : ℕ, L ≤ q → q.Prime → ∀ᶠ m : ℕ in atTop, q ∣ m → ∀ᶠ N : ℕ in atTop,
        (1 - ε) * N * (1 / (q : ℝ)) ≤
          ∑ j ∈ range N,
            if ((range (8 ^ (m * (j + 1)) + 1)).sup fun y => m * (j + 1) * Nat.primeCounting y - y) % q = t
            then (1 : ℝ) else 0) ∧
      (∀ q r : ℕ, L ≤ q → L ≤ r → q.Prime → r.Prime → q ≠ r →
        ∀ᶠ m : ℕ in atTop, q*r ∣ m → ∀ᶠ N : ℕ in atTop,
          (∑ j ∈ range N,
            if ((range (8 ^ (m * (j + 1)) + 1)).sup fun y => m * (j + 1) * Nat.primeCounting y - y) % (q*r) = t
            then (1 : ℝ) else 0) ≤ (1+ε) * N * (1/(q : ℝ)) * (1/(r : ℝ))) := by
  apply Filter.Eventually.exists (f := atTop)
  apply (eventually_ge_atTop b).and
  apply (Finset.eventually_all _).mpr
  intro t ht
  obtain ⟨A, ha⟩ := h1 t (mem_Ico.mp ht).1 ε he
  obtain ⟨B, hb⟩ := h2 t (mem_Ico.mp ht).1 ε he
  filter_upwards [eventually_ge_atTop A, eventually_ge_atTop B] with L hA hB
  exact ⟨fun q hq => ha q (hA.trans hq),
    fun q r hq hr => hb q r (hB.trans hq) (hB.trans hr)⟩

set_option maxHeartbeats 800000 in
/-- Choose the primes, then a common stride, and finally a long enough sample. -/
lemma cover_shifts (h1 : H1) (h2 : H2) (b D : ℕ) :
    ∃ K d : ℕ, D ≤ d ∧ prime (K+1) + b ≤ d ∧
      ∀ t : ℕ, 0 < t → t < b → ∃ q : ℕ, 1 < q ∧ q ≤ K ∧ q ∣ d ∧
        ((range (8 ^ d + 1)).sup fun y => d * Nat.primeCounting y - y) % q = t := by
  let T := Ico 1 b
  let ε : ℝ := 1 / (8 * ((T.card : ℝ) + 1))
  have he : 0 < ε := by unfold ε; positivity
  have he' : 8 * (T.card : ℝ) * ε ≤ 1 := by
    unfold ε
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨L, hL, hb⟩ := common_threshold h1 h2 b he
  obtain ⟨S, hp, ha⟩ := many_primes_after L (4 * ((T.card : ℝ) + 1))
  let x (m t j q : ℕ) : ℝ :=
    if ((range (8 ^ (m * (j + 1)) + 1)).sup fun y => m * (j + 1) * Nat.primeCounting y - y) % q = t then 1 else 0
  have hlow : ∀ᶠ m : ℕ in atTop, ∀ t ∈ T, ∀ q ∈ S, q ∣ m → ∀ᶠ N : ℕ in atTop,
      (1 - ε) * N * (1/(q : ℝ)) ≤ ∑ j ∈ range N, x m t j q := by
    refine (Finset.eventually_all T).mpr fun t ht =>
      (Finset.eventually_all S).mpr fun q hq => ?_
    exact (hb t ht).1 q (hp q hq).2 (hp q hq).1
  have hupp : ∀ᶠ m : ℕ in atTop, ∀ t ∈ T, ∀ q ∈ S, ∀ r ∈ S.erase q,
      q * r ∣ m → ∀ᶠ N : ℕ in atTop,
      ∑ j ∈ range N, x m t j q * x m t j r ≤ (1+ε) * N * (1/(q : ℝ)) * (1/(r : ℝ)) := by
    refine (Finset.eventually_all T).mpr fun t ht =>
      (Finset.eventually_all S).mpr fun q hq =>
        (Finset.eventually_all (S.erase q)).mpr fun r hr => ?_
    obtain ⟨hq', hLq⟩ := hp q hq
    obtain ⟨hr', hLr⟩ := hp r (mem_of_mem_erase hr)
    have hne := (ne_of_mem_erase hr).symm
    have htb := (mem_Ico.mp ht).2.trans_le hL
    have hc := (Nat.coprime_primes hq' hr').mpr hne
    simp only [x, residue_product hc (htb.trans_le hLq) (htb.trans_le hLr)]
    exact (hb t ht).2 q r hLq hLr hq' hr' hne
  let K := S.sup id
  have hK (q : ℕ) (hq : q ∈ S) : q ≤ K := le_sup (f := id) hq
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hlow.and hupp)
  let m := Nat.factorial (K + D + M + prime (K+1) + b)
  have hm : K + D + M + prime (K+1) + b ≤ m := Nat.self_le_factorial _
  have hdv (q : ℕ) (hq : q ∈ S) : q ∣ m :=
    Nat.dvd_factorial (hp q hq).1.pos (by have := hK q hq; omega)
  obtain ⟨hl, hu⟩ := hM m (by omega)
  have hN₁ : ∀ᶠ N : ℕ in atTop, ∀ t ∈ T, ∀ q ∈ S,
      (1 - ε) * N * (1/(q : ℝ)) ≤ ∑ j ∈ range N, x m t j q :=
    (Finset.eventually_all T).mpr fun t ht =>
      (Finset.eventually_all S).mpr fun q hq => hl t ht q hq (hdv q hq)
  have hN₂ : ∀ᶠ N : ℕ in atTop, ∀ t ∈ T, ∀ q ∈ S, ∀ r ∈ S.erase q,
      ∑ j ∈ range N, x m t j q * x m t j r ≤ (1+ε) * N * (1/(q : ℝ)) * (1/(r : ℝ)) := by
    refine (Finset.eventually_all T).mpr fun t ht =>
      (Finset.eventually_all S).mpr fun q hq =>
        (Finset.eventually_all (S.erase q)).mpr fun r hr => hu t ht q hq r hr ?_
    have hr' := mem_of_mem_erase hr
    have hc := (Nat.coprime_primes (hp q hq).1 (hp r hr').1).mpr (ne_of_mem_erase hr).symm
    exact hc.mul_dvd_of_dvd_of_dvd (hdv q hq) (hdv r hr')
  obtain ⟨N, hN, h₁, h₂⟩ := ((eventually_gt_atTop 0).and (hN₁.and hN₂)).exists
  have hx (t j q : ℕ) : x m t j q = 0 ∨ x m t j q = 1 := by
    unfold x
    split <;> simp
  obtain ⟨j, _, hj⟩ := simultaneous T S N hN (x m) hx rfl ha he.le he' h₁
    (fun t ht q hq r hr hne => h₂ t ht q hq r (mem_erase.mpr ⟨hne.symm, hr⟩))
  have hmd : m ≤ m * (j+1) := Nat.le_mul_of_pos_right m (Nat.succ_pos j)
  refine ⟨K, m * (j+1), by omega, by omega, ?_⟩
  intro t ht ht'
  obtain ⟨q, hq, hxq⟩ := hj t (mem_Ico.mpr ⟨ht, ht'⟩)
  refine ⟨q, (hp q hq).1.one_lt, hK q hq, dvd_mul_of_dvd_left (hdv q hq) _, ?_⟩
  simpa [x] using hxq

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a389677.main := by
  intro h1 h2 M
  by_cases hM : M ≤ 2
  · exact level_two.mono fun n hn => hM.trans hn
  rw [frequently_atTop]
  intro N
  obtain ⟨X, hx⟩ := eventually_atTop.mp counting_tail
  obtain ⟨K, d, hd, hb, hs⟩ :=
    cover_shifts h1 h2 M.toNat (prime (N+2+1) + prime 1 + X + 1)
  obtain ⟨n, hm, hf⟩ := first_support d
  have hn := late_contact (N := N+2) (by omega) hm
  refine ⟨n, by omega, ?_⟩
  have hmd : prime 1 < d := by omega
  have htD (x : ℕ) (h : 8 ^ d < x) : d * Nat.primeCounting x ≤ x := by
    have hd8 : d < 8 ^ d := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide) d)
    exact hx x (by omega) d h
  refine le_trans (show M ≤ (M.toNat : ℤ) by omega)
    (margin_at_contact (by omega) hb hm hf ?_)
  intro t ht ht'
  obtain ⟨q, hq, hK, hqd, hqt⟩ := hs t ht ht'
  exact ⟨q, hq, hK, hqd, dual_shift hmd htD hm hqd hqt⟩

end OMA.R_oeis_a389677_R2
