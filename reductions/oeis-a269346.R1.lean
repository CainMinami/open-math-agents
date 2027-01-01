import OMAStatements.S_oeis_a269346

-- Reduction oeis-a269346.R1 of A269346: Perfect cubes that are not the difference of two primes.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a269346_R1

/-!
For each trial bound B consider all pairs (q, q + 2n) in [2, B^4] with neither
endpoint having a proper divisor in [2, B]. A prime always survives. Each
surviving composite has two or three prime factors counted with multiplicity,
since four factors greater than B would make the product exceed B^4.

Give q the telescoping weight W q below and sum over X ≤ B < 2X. Write M for
the total mass. Let L be the Liouville sign, C the weighted sum of the products
of the two signs, D the weighted sum of their sums, and E the mass where at
least one endpoint has at least three factors. The three tests are

    M + 8C > 0,        M - 8D ≥ 0,        3M - 16E ≥ 0.

The first permits equally signed composites. The second only involves one
sign at a time. The last is unsigned. Add the first two scores to twice the
third to obtain 32 times the mass of two negative signs minus 32E. A positive
result forces two single prime factors. Empty blocks fail the strict test.

Conversely, even one witness suffices for all three tests on every sufficiently
late block. It contributes a fixed positive weight at each large B, while
all surviving pairs with a composite endpoint escape every fixed initial
segment. The telescoping tail bounds their combined weight, so the
criterion works even if there is only one pair.
-/

open Finset

-- On arbitrarily late blocks the Liouville correlation exceeds -1/8 of the mass.
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ K : ℕ, ∃ X ≥ K,
    let S := fun B : ℕ => (Icc 2 (B ^ 4 - 2 * n)).filter fun q =>
      ∀ a ∈ Icc 2 B, (a < q → ¬ a ∣ q) ∧ (a < q + 2 * n → ¬ a ∣ q + 2 * n)
    let W := fun q : ℕ => (Real.log q)⁻¹ - (Real.log (↑(q + 1 : ℕ)))⁻¹
    let L := fun q : ℕ => (-1 : ℝ) ^ q.primeFactorsList.length
    0 < ∑ B ∈ Ico X (2 * X), ∑ q ∈ S B, W q * (1 + 8 * L q * L (q + 2 * n))

-- Eventually the sum of the two marginal Liouville means is at most 1/8.
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ K : ℕ, ∀ X ≥ K,
    let S := fun B : ℕ => (Icc 2 (B ^ 4 - 2 * n)).filter fun q =>
      ∀ a ∈ Icc 2 B, (a < q → ¬ a ∣ q) ∧ (a < q + 2 * n → ¬ a ∣ q + 2 * n)
    let W := fun q : ℕ => (Real.log q)⁻¹ - (Real.log (↑(q + 1 : ℕ)))⁻¹
    let L := fun q : ℕ => (-1 : ℝ) ^ q.primeFactorsList.length
    0 ≤ ∑ B ∈ Ico X (2 * X), ∑ q ∈ S B, W q * (1 - 8 * (L q + L (q + 2 * n)))

-- Eventually at most 3/16 of the mass has a product of three or more factors on either side.
def H3 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ K : ℕ, ∀ X ≥ K,
    let S := fun B : ℕ => (Icc 2 (B ^ 4 - 2 * n)).filter fun q =>
      ∀ a ∈ Icc 2 B, (a < q → ¬ a ∣ q) ∧ (a < q + 2 * n → ¬ a ∣ q + 2 * n)
    let W := fun q : ℕ => (Real.log q)⁻¹ - (Real.log (↑(q + 1 : ℕ)))⁻¹
    let T := fun q : ℕ => if 3 ≤ q.primeFactorsList.length ∨ 3 ≤ (q + 2 * n).primeFactorsList.length
      then (1 : ℝ) else 0
    0 ≤ ∑ B ∈ Ico X (2 * X), ∑ q ∈ S B, W q * (3 - 16 * T q)

lemma sign_cases (k : ℕ) : (-1 : ℝ) ^ k = 1 ∨ (-1 : ℝ) ^ k = -1 := by
  induction k with
  | zero => simp
  | succ k ih => rcases ih with h | h <;> simp [pow_succ, h]

lemma prime_of_short_negative {q : ℕ} (hq : 2 ≤ q)
    (hs : (-1 : ℝ) ^ q.primeFactorsList.length = -1)
    (hl : q.primeFactorsList.length < 3) : q.Prime := by
  have h1 : q.primeFactorsList.length = 1 := by
    have h : q.primeFactorsList.length ≠ 0 := by
      simpa [List.length_eq_zero_iff, Nat.primeFactorsList_eq_nil] using
        (show ¬(q = 0 ∨ q = 1) by omega)
    have h2 : q.primeFactorsList.length ≠ 2 := by
      intro he
      norm_num [he] at hs
    omega
  obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp h1
  have hpr : p.Prime := Nat.prime_of_mem_primeFactorsList (n := q) (by simp [hp])
  have heq := Nat.prod_primeFactorsList (n := q) (by omega)
  simp [hp] at heq
  exact heq ▸ hpr

lemma logWeightPos {q : ℕ} (h : 2 ≤ q) :
    0 < (Real.log q)⁻¹ - (Real.log (↑(q + 1 : ℕ)))⁻¹ := by
  have hq : (1 : ℝ) < q := by exact_mod_cast h
  apply sub_pos.mpr
  apply (inv_lt_inv₀ (Real.log_pos (by push_cast; linarith)) (Real.log_pos hq)).mpr
  exact Real.log_lt_log (by linarith) (by push_cast; linarith)

-- A pair that fails simultaneous primality has nonpositive combined score.
lemma pointTest (q p : ℕ) (hq : 2 ≤ q) (hp : 2 ≤ p) (bad : ¬(q.Prime ∧ p.Prime)) :
    let L := fun m : ℕ => (-1 : ℝ) ^ m.primeFactorsList.length
    let t := if 3 ≤ q.primeFactorsList.length ∨ 3 ≤ p.primeFactorsList.length
      then (1 : ℝ) else 0
    (1 + 8 * L q * L p) + (1 - 8 * (L q + L p)) + 2 * (3 - 16 * t) ≤ 0 := by
  dsimp only
  split
  · rcases sign_cases q.primeFactorsList.length with a|a <;>
      rcases sign_cases p.primeFactorsList.length with b|b <;> norm_num [a,b]
  · rename_i ht
    push Not at ht
    rcases sign_cases q.primeFactorsList.length with a|a <;>
      rcases sign_cases p.primeFactorsList.length with b|b <;> norm_num [a,b]
    exact bad ⟨prime_of_short_negative hq a ht.1, prime_of_short_negative hp b ht.2⟩

lemma blockSuffices (n X : ℕ) :
  let S := fun B : ℕ => (Icc 2 (B ^ 4 - 2 * n)).filter fun q =>
      ∀ a ∈ Icc 2 B, (a < q → ¬ a ∣ q) ∧ (a < q + 2 * n → ¬ a ∣ q + 2 * n)
  let W := fun q : ℕ => (Real.log q)⁻¹ - (Real.log (↑(q + 1 : ℕ)))⁻¹
  let L := fun q : ℕ => (-1 : ℝ) ^ q.primeFactorsList.length
  let T := fun q : ℕ => if 3 ≤ q.primeFactorsList.length ∨ 3 ≤ (q + 2 * n).primeFactorsList.length
      then (1 : ℝ) else 0
  let U := fun q : ℕ => 1 + 8 * L q * L (q + 2 * n)
  let V := fun q : ℕ => 1 - 8 * (L q + L (q + 2 * n))
  let F := fun q : ℕ => 3 - 16 * T q
  let A := fun (X : ℕ) (f : ℕ → ℝ) =>
      ∑ B ∈ Ico X (2 * X), ∑ q ∈ S B, W q * f q
  0 < A X U → 0 ≤ A X V → 0 ≤ A X F →
  ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p = q + 2 * n := by
  intro S W L T U V F A hU hV hF
  by_contra h
  have hle : A X U + A X V + 2 * A X F ≤ 0 := by
    dsimp only [A]
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_nonpos fun B _ => sum_nonpos fun q hq => ?_
    have hq2 : 2 ≤ q := (mem_Icc.mp (mem_filter.mp hq).1).1
    have bad : ¬(q.Prime ∧ (q + 2 * n).Prime) :=
      fun hp => h ⟨_, _, hp.2, hp.1, rfl⟩
    have hm : U q + V q + 2 * F q ≤ 0 := pointTest q (q + 2 * n) hq2 (by omega) bad
    have hw : 0 < W q := logWeightPos hq2
    linarith only [mul_nonpos_of_nonneg_of_nonpos hw.le hm]
  linarith

-- For the converse we need uniform control of the contribution beyond M.
lemma logTail {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N) :
    ∑ q ∈ Ico M N, ((Real.log q)⁻¹ - (Real.log (↑(q + 1 : ℕ)))⁻¹) ≤ (Real.log M)⁻¹ := by
  have hh := sum_Ico_sub (fun q : ℕ => -(Real.log q)⁻¹) hMN
  simp only [neg_sub_neg] at hh
  have hn : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have h := inv_pos.mpr (Real.log_pos hn)
  linarith

lemma smallTail (c : ℝ) (hc : 0 < c) :
    ∃ M : ℕ, 2 ≤ M ∧ 16 * (Real.log M)⁻¹ < c := by
  have ht : Filter.Tendsto (fun m : ℕ => (Real.log m)⁻¹) Filter.atTop (nhds 0) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds (show (0:ℝ) < c / 16 by linarith)))
  refine ⟨max m 2, le_max_right _ _, ?_⟩
  linarith [hm (max m 2) (le_max_left _ _)]

lemma trialPair {n x B : ℕ} (hx : 2 ≤ x) (hxB : x + 2 * n ≤ B)
    (h : ∀ a ∈ Icc 2 B, (a < x → ¬ a ∣ x) ∧ (a < x + 2 * n → ¬ a ∣ x + 2 * n)) :
    x.Prime ∧ (x + 2 * n).Prime := by
  constructor
  · refine Nat.prime_def_lt.mpr ⟨hx, fun a ha hd => ?_⟩
    have hpos := Nat.pos_of_dvd_of_pos hd (show 0 < x by omega)
    by_contra hne
    exact (h a (mem_Icc.mpr (by omega))).1 ha hd
  · refine Nat.prime_def_lt.mpr ⟨by omega, fun a ha hd => ?_⟩
    have hpos := Nat.pos_of_dvd_of_pos hd (show 0 < x + 2 * n by omega)
    by_contra hne
    exact (h a (mem_Icc.mpr (by omega))).2 ha hd

-- A single witness eventually outweighs the entire negative contribution
-- for any score bounded below by -16 and at least one on prime pairs.
lemma eventualPositive {n x : ℕ} (hx : x.Prime) (hp : (x + 2 * n).Prime)
    (f : ℕ → ℝ) (lo : ∀ q, -16 ≤ f q)
    (pos : ∀ q : ℕ, q.Prime → (q + 2 * n).Prime → 1 ≤ f q) :
  let S := fun B : ℕ => (Icc 2 (B ^ 4 - 2 * n)).filter fun q =>
      ∀ a ∈ Icc 2 B, (a < q → ¬ a ∣ q) ∧ (a < q + 2 * n → ¬ a ∣ q + 2 * n)
  let W := fun q : ℕ => (Real.log q)⁻¹ - (Real.log (↑(q + 1 : ℕ)))⁻¹
  ∃ K : ℕ, ∀ X ≥ K, 0 < ∑ B ∈ Ico X (2 * X), ∑ q ∈ S B, W q * f q := by
  intro S W
  have hx2 := hx.two_le
  have hw : 0 < W x := logWeightPos hx2
  obtain ⟨M, hM, ht⟩ := smallTail (W x) hw
  let D := M + x + 1
  refine ⟨D + 2 * n, fun X hX => ?_⟩
  have hD : M ≤ D ∧ x < D := by dsimp [D]; omega
  have hstep : ∀ B ∈ Ico X (2 * X), 0 < ∑ q ∈ S B, W q * f q := by
    intro B hB
    have hXB := (mem_Ico.mp hB).1
    have h4 : B ≤ B ^ 4 := Nat.le_self_pow (by decide) B
    have hmem : x ∈ S B := by
      refine mem_filter.mpr ⟨mem_Icc.mpr (by omega), fun a ha => ?_⟩
      have ha2 := (mem_Icc.mp ha).1
      constructor
      · intro ha' hd
        have := (Nat.dvd_prime hx).mp hd
        omega
      · intro ha' hd
        have := (Nat.dvd_prime hp).mp hd
        omega
    let A := (S B).filter fun q => q < D
    let E := (S B).filter fun q => ¬ q < D
    have hbase : W x ≤ ∑ q ∈ A, W q * f q := by
      have hxx : x ∈ A := mem_filter.mpr ⟨hmem, hD.2⟩
      refine (le_mul_of_one_le_right hw.le (pos x hx hp)).trans (single_le_sum (f := fun q => W q * f q) ?_ hxx)
      intro q hq
      obtain ⟨hqs, hqd⟩ := mem_filter.mp hq
      obtain ⟨hi, hc⟩ := mem_filter.mp hqs
      have hq2 := (mem_Icc.mp hi).1
      obtain ⟨hq', hr'⟩ := trialPair hq2 (by omega : q + 2 * n ≤ B) hc
      exact mul_nonneg (logWeightPos hq2).le (le_trans zero_le_one (pos q hq' hr'))
    have hweight : ∑ q ∈ E, W q ≤ (Real.log M)⁻¹ := by
      refine le_trans ?_ (logTail (N := B^4+1) hM (by omega))
      apply sum_le_sum_of_subset_of_nonneg
      · intro q hq
        obtain ⟨hi, hd⟩ := mem_filter.mp hq
        have hb := (mem_Icc.mp (mem_filter.mp hi).1).2
        exact mem_Ico.mpr (by omega)
      · intro q hq _
        exact (logWeightPos (hM.trans (mem_Ico.mp hq).1)).le
    have herr : -16 * ∑ q ∈ E, W q ≤ ∑ q ∈ E, W q * f q := by
      rw [mul_sum]
      refine sum_le_sum fun q hq => ?_
      have hq2 := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (lo q) (logWeightPos hq2).le
    rw [← sum_filter_add_sum_filter_not (S B) (fun q => q < D)]
    change 0 < (∑ q ∈ A, W q * f q) + ∑ q ∈ E, W q * f q
    linarith
  exact sum_pos' (fun B hB => (hstep B hB).le)
    ⟨X, mem_Ico.mpr (by omega), hstep X (mem_Ico.mpr (by omega))⟩

lemma pairGivesBlocks (n : ℕ) :
  let S := fun B : ℕ => (Icc 2 (B ^ 4 - 2 * n)).filter fun q =>
      ∀ a ∈ Icc 2 B, (a < q → ¬ a ∣ q) ∧ (a < q + 2 * n → ¬ a ∣ q + 2 * n)
  let W := fun q : ℕ => (Real.log q)⁻¹ - (Real.log (↑(q + 1 : ℕ)))⁻¹
  let L := fun q : ℕ => (-1 : ℝ) ^ q.primeFactorsList.length
  let T := fun q : ℕ => if 3 ≤ q.primeFactorsList.length ∨ 3 ≤ (q + 2 * n).primeFactorsList.length
      then (1 : ℝ) else 0
  let U := fun q : ℕ => 1 + 8 * L q * L (q + 2 * n)
  let V := fun q : ℕ => 1 - 8 * (L q + L (q + 2 * n))
  let F := fun q : ℕ => 3 - 16 * T q
  let A := fun (X : ℕ) (f : ℕ → ℝ) =>
      ∑ B ∈ Ico X (2 * X), ∑ q ∈ S B, W q * f q
  (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p = q + 2 * n) →
  ∃ K : ℕ, ∀ X ≥ K, 0 < A X U ∧ 0 < A X V ∧ 0 < A X F := by
  intro S W L T U V F A hp
  obtain ⟨_, x, hp, hx, rfl⟩ := hp
  have h1 : ∀ q, -16 ≤ U q := by
    intro q
    rcases sign_cases q.primeFactorsList.length with a|a <;>
      rcases sign_cases (q + 2 * n).primeFactorsList.length with b|b <;>
      norm_num [U,L,a,b]
  have h2 : ∀ q, -16 ≤ V q := by
    intro q
    rcases sign_cases q.primeFactorsList.length with a|a <;>
      rcases sign_cases (q + 2 * n).primeFactorsList.length with b|b <;>
      norm_num [V,L,a,b]
  have h3 : ∀ q, -16 ≤ F q := by
    intro q
    dsimp only [F,T]
    split <;> norm_num
  obtain ⟨i, hi⟩ := eventualPositive hx hp U h1 (by
    intro q hq hr
    norm_num [U,L,Nat.primeFactorsList_prime hq,Nat.primeFactorsList_prime hr])
  obtain ⟨j, hj⟩ := eventualPositive hx hp V h2 (by
    intro q hq hr
    norm_num [V,L,Nat.primeFactorsList_prime hq,Nat.primeFactorsList_prime hr])
  obtain ⟨k, hk⟩ := eventualPositive hx hp F h3 (by
    intro q hq hr
    norm_num [F,T,Nat.primeFactorsList_prime hq,Nat.primeFactorsList_prime hr])
  exact ⟨i+j+k, fun X hX => ⟨hi X (by omega), hj X (by omega), hk X (by omega)⟩⟩

-- The three estimates taken together have precisely the strength of the claim.
lemma criterion :
    (H1 ∧ H2 ∧ H3) ↔
    (∀ n : ℕ, 1 ≤ n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p = q + 2 * n) := by
  constructor
  · rintro ⟨hc, hm, ht⟩ n hn
    obtain ⟨i, hi⟩ := hm n hn
    obtain ⟨j, hj⟩ := ht n hn
    obtain ⟨X, hX, hu⟩ := hc n hn (max i j)
    exact blockSuffices n X hu (hi X (le_trans (le_max_left _ _) hX))
      (hj X (le_trans (le_max_right _ _) hX))
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro n hn K
      obtain ⟨i, hi⟩ := pairGivesBlocks n (h n hn)
      exact ⟨max i K, le_max_right _ _, (hi _ (le_max_left _ _)).1⟩
    · intro n hn
      obtain ⟨i, hi⟩ := pairGivesBlocks n (h n hn)
      exact ⟨i, fun X hX => (hi X hX).2.1.le⟩
    · intro n hn
      obtain ⟨i, hi⟩ := pairGivesBlocks n (h n hn)
      exact ⟨i, fun X hX => (hi X hX).2.2.le⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a269346.main := by
  intro hc hm ht
  exact criterion.mp ⟨hc, hm, ht⟩

end OMA.R_oeis_a269346_R1
