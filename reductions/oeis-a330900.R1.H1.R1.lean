import OMAReductions.R_oeis_a330900_R1

-- Credit: @al5ar8

/-!
# Odd A066038 inputs via two shifted-prime sums

Original question: Amiram Eldar, https://oeis.org/A330900, counting Joseph L.
Pe's https://oeis.org/A066038. The statement is by Sudharsan Rajendiran and
the odd-input hypothesis is from @al5ar8's reduction #424163.

Let β(b) be the sum of the distinct prime divisors of b. Luca and Moodley,
Archivum Mathematicum 56 (2020), https://doi.org/10.5817/AM2020-1-49,
§§2.1–2.3, separate smooth inputs and large square divisors before considering
the shift p+β(m). The earlier public A330900 note by @perturbedmuffin also
identifies the averaged prime-pair issue. Here we give an elementary Lean
estimate for the full exceptional set at X = 10^n and an exact bijection.

For any fixed positive integer A, numbers whose largest prime divisor p
occurs at least twice are covered by
* numbers supported on primes ≤ An, at most 2^π(An) √X ≤ 8^n eventually
  by the smooth-number bound and the Chebyshev upper estimate, and
* multiples of k² for some k > An, at most X/(An) in total by telescoping.
Since X ≤ 40 n π(X) for n ≥ 3, taking A arbitrarily large proves an o(π(X))
bound. No error estimate for shifted primes is used here.

For the remaining odd b let p be its largest prime divisor and b = p m.
Then m > 1 and every prime divisor of m is strictly below p. The test on β(b)
becomes primality of p+β(m). Conversely each qualifying pair gives exactly one
such b. For p² > X the size condition p m ≤ X already forces m < p. This
removes the smoothness restriction on the second coordinate in the first sum.

The two leading constants are hypotheses. The familiar heuristic with local
weight 1/log p predicts mass ∫_{1/2}^1 dt/t² = 1 on the range p > √X with
t = log p / log X. Restricting to odd inputs predicts 1/2 there. The second
coefficient is the remaining conjectured mass. No probabilistic assertion or
prime number theorem is invoked in the proof.
-/

namespace OMA.R_oeis_a330900_R1_H1_R1

open Finset Filter Asymptotics OMA.S_oeis_a330900

/-- Long prime variable. The second coordinate is automatically smaller than p. -/
def H1 : Prop :=
  IsEquivalent atTop
    (fun n : ℕ =>
      let X : ℕ := 10 ^ n
      let S := ((Icc 2 X ×ˢ Icc 2 X).filter (fun z : ℕ × ℕ =>
          z.1.Prime ∧ Odd z.1 ∧ Odd z.2 ∧ z.1 * z.2 ≤ X ∧
          (z.1 + ∑ q ∈ z.2.primeFactors, q).Prime))
      ((S.filter (fun z => X < z.1 ^ 2)).card : ℝ))
    (fun n : ℕ => (1 / 2 : ℝ) * Nat.primeCounting (10 ^ n))

/-- Short prime variable. The second coordinate must have all its prime divisors below p. -/
def H2 : Prop :=
  IsEquivalent atTop
    (fun n : ℕ =>
      let X : ℕ := 10 ^ n
      let S := ((Icc 2 X ×ˢ Icc 2 X).filter (fun z : ℕ × ℕ =>
          z.1.Prime ∧ Odd z.1 ∧ Odd z.2 ∧ z.1 * z.2 ≤ X ∧
          (z.1 + ∑ q ∈ z.2.primeFactors, q).Prime))
      let T := S.filter (fun z => ∀ q ∈ z.2.primeFactors, q < z.1)
      ((T.filter (fun z => z.1 ^ 2 ≤ X)).card : ℝ))
    (fun n : ℕ => (Real.exp Real.eulerMascheroniConstant - 1) / 2 *
      Nat.primeCounting (10 ^ n))

/-- A covering estimate for large square divisors. Primality is not required. -/
lemma large_square_bound (X T : ℕ) (hT : 0 < T) :
    (((Icc 1 X).filter (fun m => ∃ p ∈ Ioc T X, p ^ 2 ∣ m)).card : ℝ) ≤ (X : ℝ) / T := by
  let B := fun i : ℕ => (Icc 1 (X / (i + 1) ^ 2)).image (fun z => (i + 1) ^ 2 * z)
  have cover : (Icc 1 X).filter (fun m => ∃ p ∈ Ioc T X, p ^ 2 ∣ m) ⊆
      (Ico T X).biUnion B := by
    intro m hm
    obtain ⟨hx, p, hp, hd⟩ := mem_filter.mp hm
    obtain ⟨hl, hu⟩ := mem_Icc.mp hx
    obtain ⟨ht, hx⟩ := mem_Ioc.mp hp
    obtain ⟨z, rfl⟩ := hd
    cases p with
    | zero => omega
    | succ i =>
      refine mem_biUnion.mpr ⟨i, mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      refine mem_image.mpr ⟨z, mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · by_contra! h
        have : z = 0 := by omega
        simp [this] at hl
      · exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm]; exact hu)
  have bound (i : ℕ) (hi : i ∈ Ico T X) :
      ((B i).card : ℝ) ≤ (X : ℝ) / i - X / ((i + 1 : ℕ) : ℝ) := by
    have hi' : 0 < i := hT.trans_le (mem_Ico.mp hi).1
    have hiR : 0 < (i : ℝ) := by exact_mod_cast hi'
    have hc : (B i).card ≤ X / (i + 1) ^ 2 := by
      unfold B
      exact card_image_le.trans (by simp)
    calc
      _ ≤ ((X / (i + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hc
      _ ≤ (X : ℝ) / (((i + 1) ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
      _ ≤ _ := by
        push_cast
        field_simp
        nlinarith [show (0 : ℝ) ≤ X by positivity]
  calc
    _ ≤ ((∑ i ∈ Ico T X, (B i).card : ℕ) : ℝ) := by
      exact_mod_cast (card_le_card cover).trans card_biUnion_le
    _ = ∑ i ∈ Ico T X, ((B i).card : ℝ) := Nat.cast_sum _ _
    _ ≤ ∑ i ∈ Ico T X, ((X : ℝ) / i - X / ((i + 1 : ℕ) : ℝ)) := sum_le_sum bound
    _ ≤ _ := by
      by_cases ht : T ≤ X
      · have htel := sum_Ico_sub (fun i : ℕ => -((X : ℝ) / i)) ht
        simp only [neg_sub_neg] at htel
        rw [htel]
        exact sub_le_self _ (by positivity)
      · rw [Ico_eq_empty_of_le (by omega : X ≤ T), sum_empty]
        positivity

/-- Only the weak fact π(An) ≤ n eventually for any fixed A is needed. -/
lemma few_small_primes (A : ℕ) (hA : 0 < A) :
    ∀ᶠ n : ℕ in atTop, Nat.primeCounting (A * n) ≤ n := by
  have ha : (0 : ℝ) < A := by exact_mod_cast hA
  have ht : Tendsto (fun n : ℕ => ((A * n : ℕ) : ℝ)) atTop atTop := by
    simp only [Nat.cast_mul]
    exact Tendsto.const_mul_atTop ha tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (Chebyshev.eventually_primeCounting_le zero_lt_one),
    (Real.tendsto_log_atTop.comp ht).eventually
      (eventually_ge_atTop ((Real.log 4 + 1) * A)), ht.eventually (eventually_gt_atTop 1)]
    with n hu hl h
  rw [Nat.floor_natCast] at hu
  have hp := Real.log_pos h
  have hbound : (Real.log 4 + 1) * ((A * n : ℕ) : ℝ) ≤ n * Real.log ((A * n : ℕ) : ℝ) := by
    calc
      _ = (n : ℝ) * ((Real.log 4 + 1) * A) := by push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)
  exact_mod_cast hu.trans ((div_le_iff₀ hp).mpr hbound)

lemma smooth_bound (A : ℕ) (hA : 0 < A) :
    ∀ᶠ n : ℕ in atTop, (Nat.smoothNumbersUpTo (10 ^ n) (A * n + 1)).card ≤ 8 ^ n := by
  filter_upwards [few_small_primes A hA] with n hn
  apply (Nat.smoothNumbersUpTo_card_le _ _).trans
  rw [Nat.primesBelow_card_eq_primeCounting', ← Nat.primeCounting_eq_primeCounting'_succ]
  have hs : Nat.sqrt (10 ^ n) ≤ 4 ^ n := by
    have h := (Nat.sqrt_le (10 ^ n)).trans (Nat.pow_le_pow_left (by decide : 10 ≤ 16) n)
    rw [show (16 : ℕ) = 4 * 4 by decide, mul_pow] at h
    by_contra! hh
    exact h.not_gt (Nat.mul_self_lt_mul_self hh)
  rw [show (8 : ℕ) = 2 * 4 by decide, mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hn) hs

/-- A weak explicit Chebyshev lower bound suffices at the decimal cutoffs. -/
lemma decimal_chebyshev {n : ℕ} (hn : 3 ≤ n) :
    (10 : ℝ) ^ n ≤ 40 * (n : ℝ) * Nat.primeCounting (10 ^ n) := by
  have small : 4 * (1 + 10 * n) ≤ (10 : ℕ) ^ n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ]; omega
  have hs : 4 * (1 + 10 * (n : ℝ)) ≤ (10 : ℝ) ^ n := by exact_mod_cast small
  have h := (Chebyshev.psi_ge (10 ^ n)).trans (Chebyshev.psi_le_primeCounting_mul_log _)
  push_cast at h
  have hx : 1 ≤ (10 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hl := Real.log_le_log (by positivity : (0 : ℝ) < 10 ^ n + 1)
    (show (10 : ℝ) ^ n + 1 ≤ 2 * 10 ^ n by linarith)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hl
  rw [Real.log_pow] at h
  have hu := mul_le_mul_of_nonneg_left
    (Real.log_le_self (by norm_num : (0 : ℝ) ≤ 10)) (Nat.cast_nonneg n)
  have hlo := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ Real.log 2 by
    linarith [Real.log_two_gt_d9]) (show 0 ≤ (10 : ℝ) ^ n by positivity)
  linarith [Real.log_two_lt_d9, mul_le_mul_of_nonneg_left hu
    (Nat.cast_nonneg (Nat.primeCounting (10 ^ n)) : (0 : ℝ) ≤ _)]

lemma small_exponential (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (8 : ℝ) ^ n ≤ ε * Nat.primeCounting (10 ^ n) := by
  have h := tendsto_pow_const_mul_const_pow_of_lt_one 1
    (by norm_num : (0 : ℝ) ≤ 8 / 10) (by norm_num)
  filter_upwards [eventually_ge_atTop 3, h.eventually (gt_mem_nhds (by positivity : 0 < ε / 40))]
    with n hn hl
  rw [pow_one, div_pow, ← mul_div_assoc] at hl
  have hm := (div_lt_div_iff₀ (by positivity) (by positivity)).mp hl
  have hp := mul_le_mul_of_nonneg_left (decimal_chebyshev hn) he.le
  apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) by exact_mod_cast (by omega : 0 < n))
  linarith

/-- Uniform over all subsets with a repeated largest prime divisor. -/
lemma repeated_max_negligible (S : ℕ → Finset ℕ)
    (hS : ∀ n, ∀ m ∈ S n, m ∈ Icc 1 (10 ^ n) ∧
      ∃ p ∈ m.primeFactors, (∀ q ∈ m.primeFactors, q ≤ p) ∧ p ^ 2 ∣ m) :
    (fun n => ((S n).card : ℝ)) =o[atTop] (fun n => (Nat.primeCounting (10 ^ n) : ℝ)) := by
  apply isLittleO_iff.mpr
  intro ε he
  obtain ⟨A, hA⟩ := exists_nat_gt (80 / ε)
  have ha : (0 : ℝ) < A := lt_trans (by positivity) hA
  have ha' : 0 < A := by exact_mod_cast ha
  filter_upwards [eventually_ge_atTop 3, smooth_bound A ha',
    small_exponential (ε / 2) (half_pos he)] with n hn hs he'
  let T := A * n
  let X : ℕ := 10 ^ n
  let U := Nat.smoothNumbersUpTo X (T + 1)
  let V := (Icc 1 X).filter (fun m => ∃ p ∈ Ioc T X, p ^ 2 ∣ m)
  have cov : S n ⊆ U ∪ V := by
    intro m hm
    obtain ⟨hmx, p, hp, hmax, hd⟩ := hS n m hm
    obtain ⟨hl, hu⟩ := mem_Icc.mp hmx
    apply mem_union.mpr
    by_cases hpt : p ≤ T
    · left
      refine Nat.mem_smoothNumbersUpTo.mpr ⟨hu, Nat.mem_smoothNumbers_of_primeFactors_subset
        (by omega) (fun q hq => mem_range.mpr ?_)⟩
      exact Nat.lt_succ_of_le ((hmax q hq).trans hpt)
    · exact Or.inr (mem_filter.mpr ⟨hmx, p, mem_Ioc.mpr
        ⟨lt_of_not_ge hpt, (Nat.le_of_mem_primeFactors hp).trans hu⟩, hd⟩)
  have hT : 0 < T := Nat.mul_pos ha' (by omega)
  have hv : (V.card : ℝ) ≤ ε / 2 * Nat.primeCounting X := by
    apply (large_square_bound X T hT).trans
    apply (div_le_iff₀ (by exact_mod_cast hT : (0 : ℝ) < T)).mpr
    have hmul := mul_le_mul_of_nonneg_right ((div_lt_iff₀ he).mp hA).le
      (show 0 ≤ (n : ℝ) * Nat.primeCounting X by positivity)
    dsimp only [T, X] at hmul ⊢
    push_cast
    linarith [decimal_chebyshev hn]
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  calc
    _ ≤ (U.card : ℝ) + V.card := by exact_mod_cast (card_le_card cov).trans (card_union_le _ _)
    _ ≤ (8 : ℝ) ^ n + ε / 2 * Nat.primeCounting X := add_le_add (by exact_mod_cast hs) hv
    _ ≤ _ := by unfold X; linarith

lemma support_mul {p m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    (p * m).primeFactors = insert p m.primeFactors := by
  rw [Nat.primeFactors_mul hp.ne_zero hm.ne', hp.primeFactors]
  simp

lemma pair_test {p m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hs : ∀ q ∈ m.primeFactors, q < p) :
    IsA066038 (p * m) ↔ 1 < m ∧ (p + ∑ q ∈ m.primeFactors, q).Prime := by
  have hpm : p ∉ m.primeFactors := fun h => (hs p h).false
  unfold IsA066038
  rw [support_mul hp hm, card_insert_of_notMem hpm, sum_insert hpm]
  have h : 0 < m.primeFactors.card ↔ 1 < m := card_pos.trans Nat.nonempty_primeFactors
  exact and_congr (by omega) Iff.rfl

lemma strict_largest {p m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hs : ∀ q ∈ m.primeFactors, q < p) :
    p ∈ (p * m).primeFactors ∧ (∀ q ∈ (p * m).primeFactors, q ≤ p) ∧
      ¬ p ^ 2 ∣ p * m := by
  rw [support_mul hp hm]
  refine ⟨mem_insert_self _ _, ?_, ?_⟩
  · intro q hq
    rcases mem_insert.mp hq with rfl | h
    · exact le_rfl
    · exact (hs q h).le
  · intro h
    rw [sq] at h
    have hd := Nat.dvd_of_mul_dvd_mul_left hp.pos h
    exact (hs p (hp.mem_primeFactors hd hm.ne')).false

lemma from_single_largest {b : ℕ} (hb : IsA066038 b)
    (hr : ¬ ∃ p ∈ b.primeFactors, (∀ q ∈ b.primeFactors, q ≤ p) ∧ p ^ 2 ∣ b) :
    ∃ p m : ℕ, b = p * m ∧ p.Prime ∧ 1 < m ∧
      (p + ∑ q ∈ m.primeFactors, q).Prime ∧ ∀ q ∈ m.primeFactors, q < p := by
  have hn : b.primeFactors.Nonempty := card_pos.mp (lt_of_lt_of_le (by decide) hb.1)
  have hmax : ∃ p ∈ b.primeFactors, ∀ q ∈ b.primeFactors, q ≤ p :=
    ⟨_, max'_mem _ hn, fun q hq => le_max' _ q hq⟩
  obtain ⟨p, hp, ht⟩ := hmax
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hp2 : ¬ p ^ 2 ∣ b := fun h => hr ⟨p, hp, ht, h⟩
  obtain ⟨m, rfl⟩ := Nat.dvd_of_mem_primeFactors hp
  have hm : 0 < m := Nat.pos_of_ne_zero (by intro h; simp [h] at hp)
  have hs : ∀ q ∈ m.primeFactors, q < p := by
    intro q hq
    have hq' : q ∈ (p * m).primeFactors := by
      rw [support_mul hpp hm]
      exact mem_insert_of_mem hq
    apply lt_of_le_of_ne (ht q hq')
    intro he
    subst q
    apply hp2
    rw [sq]
    exact mul_dvd_mul_left _ (Nat.dvd_of_mem_primeFactors hq)
  obtain ⟨hm', hprime⟩ := (pair_test hpp hm hs).mp hb
  exact ⟨p, m, rfl, hpp, hm', hprime, hs⟩

/-- Exact finite decomposition, including the boundary p² = X in the second count. -/
lemma count_pairs (X : ℕ) :
    let A := (Icc 1 X).filter (fun b => IsA066038 b ∧ Odd b)
    let S := ((Icc 2 X ×ˢ Icc 2 X).filter (fun z : ℕ × ℕ =>
      z.1.Prime ∧ Odd z.1 ∧ Odd z.2 ∧ z.1 * z.2 ≤ X ∧
      (z.1 + ∑ q ∈ z.2.primeFactors, q).Prime))
    let T := S.filter (fun z => ∀ q ∈ z.2.primeFactors, q < z.1)
    A.card = (S.filter (fun z => X < z.1 ^ 2)).card +
      (T.filter (fun z => z.1 ^ 2 ≤ X)).card +
      (A.filter (fun b : ℕ => ∃ p ∈ b.primeFactors, (∀ q ∈ b.primeFactors, q ≤ p) ∧ p ^ 2 ∣ b)).card := by
  intro A S T
  let R := fun b : ℕ => ∃ p ∈ b.primeFactors, (∀ q ∈ b.primeFactors, q ≤ p) ∧ p ^ 2 ∣ b
  have entry (z : ℕ × ℕ) (hz : z ∈ T) :
      z.1 * z.2 ∈ A ∧ z.1 ∈ (z.1 * z.2).primeFactors ∧
      (∀ q ∈ (z.1 * z.2).primeFactors, q ≤ z.1) ∧ ¬ z.1 ^ 2 ∣ z.1 * z.2 := by
    obtain ⟨hs, hlt⟩ := mem_filter.mp hz
    obtain ⟨hr, hp, ho, hm, hu, ht⟩ := mem_filter.mp hs
    have hm' := (mem_Icc.mp (mem_product.mp hr).2).1
    have hpos : 0 < z.2 := by omega
    refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp.pos hpos, hu⟩, ?_,
      Nat.odd_mul.mpr ⟨ho, hm⟩⟩, strict_largest hp hpos hlt⟩
    exact (pair_test hp hpos hlt).mpr ⟨hm', ht⟩
  have bij : T.card = (A.filter (fun b => ¬ R b)).card := by
    apply card_bij (fun z _ => z.1 * z.2)
    · intro z hz
      obtain ⟨ha, hp, ht, hn⟩ := entry z hz
      refine mem_filter.mpr ⟨ha, ?_⟩
      rintro ⟨p, hp', ht', hd⟩
      have he := le_antisymm (ht p hp') (ht' _ hp)
      exact hn (he ▸ hd)
    · intro z hz w hw he
      obtain ⟨_, hp, ht, _⟩ := entry z hz
      obtain ⟨_, hp', ht', _⟩ := entry w hw
      rw [he] at hp ht
      have heq := le_antisymm (ht' _ hp) (ht _ hp')
      apply Prod.ext heq
      rw [heq] at he
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_primeFactors hp') he
    · intro b hb
      obtain ⟨ha, hr⟩ := mem_filter.mp hb
      obtain ⟨hx, ht, ho⟩ := mem_filter.mp ha
      obtain ⟨p, m, rfl, hp, hm, ht', hs⟩ := from_single_largest ht hr
      obtain ⟨hl, hu⟩ := mem_Icc.mp hx
      obtain ⟨hop, hom⟩ := Nat.odd_mul.mp ho
      have hpx := (Nat.le_of_dvd hl (dvd_mul_right p m)).trans hu
      have hmx := (Nat.le_of_dvd hl (dvd_mul_left m p)).trans hu
      refine ⟨(p, m), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_Icc.mpr ⟨hp.two_le, hpx⟩, mem_Icc.mpr ⟨hm, hmx⟩⟩,
        hp, hop, hom, hu, ht'⟩, hs⟩, rfl⟩
  have large : T.filter (fun z => X < z.1 ^ 2) = S.filter (fun z => X < z.1 ^ 2) := by
    ext z
    simp only [T, mem_filter]
    refine ⟨fun ⟨⟨h, _⟩, h'⟩ => ⟨h, h'⟩, ?_⟩
    rintro ⟨hz, hx⟩
    have hle := (mem_filter.mp hz).2.2.2.2.1
    refine ⟨⟨hz, fun q hq => (Nat.le_of_mem_primeFactors hq).trans_lt ?_⟩, hx⟩
    by_contra! h
    exact hx.not_ge (by rw [sq]; exact (Nat.mul_le_mul_left _ h).trans hle)
  have sp := card_filter_add_card_filter_not (s := T) (fun z => X < z.1 ^ 2)
  simp only [not_lt, large] at sp
  rw [sp, bij, add_comm]
  exact (card_filter_add_card_filter_not (s := A) R).symm

theorem main : H1 → H2 → OMA.R_oeis_a330900_R1.H1 := by
  intro h₁ h₂
  let R := fun b : ℕ => ∃ p ∈ b.primeFactors, (∀ q ∈ b.primeFactors, q ≤ p) ∧ p ^ 2 ∣ b
  let E := fun n : ℕ =>
    ((Icc 1 (10 ^ n)).filter (fun b => IsA066038 b ∧ Odd b)).filter R
  have hE := repeated_max_negligible E (by
    intro n m hm
    obtain ⟨h, h'⟩ := mem_filter.mp hm
    exact ⟨(mem_filter.mp h).1, h'⟩)
  have hg : 1 < Real.exp Real.eulerMascheroniConstant := by
    apply Real.one_lt_exp_iff.mpr
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hpos₁ : 0 ≤ (fun n : ℕ => (1 / 2 : ℝ) * Nat.primeCounting (10 ^ n)) :=
    fun _ => mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  have hpos₂ : 0 ≤ (fun n : ℕ => (Real.exp Real.eulerMascheroniConstant - 1) / 2 *
      Nat.primeCounting (10 ^ n)) :=
    fun _ => mul_nonneg (div_nonneg (sub_nonneg.mpr hg.le) (by norm_num)) (Nat.cast_nonneg _)
  unfold H1 at h₁
  unfold H2 at h₂
  have hs := IsEquivalent.add_add_of_nonneg hpos₁ hpos₂ h₁ h₂
  let g := fun n : ℕ => Real.exp Real.eulerMascheroniConstant / 2 *
    (Nat.primeCounting (10 ^ n) : ℝ)
  have he : (fun n => ((E n).card : ℝ)) =o[atTop] g :=
    hE.const_mul_right (by positivity : Real.exp Real.eulerMascheroniConstant / 2 ≠ 0)
  unfold OMA.R_oeis_a330900_R1.H1
  refine ((hs.congr_right ?_).add_isLittleO he).congr_left ?_
  · filter_upwards with n
    simp only [Pi.add_apply, g]
    ring
  · filter_upwards with n
    simpa only [Pi.add_apply, E, R, Nat.cast_add] using
      congrArg (fun k : ℕ => (k : ℝ)) (count_pairs (10 ^ n)).symm

end OMA.R_oeis_a330900_R1_H1_R1
