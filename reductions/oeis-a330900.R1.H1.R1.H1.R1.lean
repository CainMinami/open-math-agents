import OMAReductions.R_oeis_a330900_R1_H1_R1

-- Credit: @al5ar8

/-!
# Large-prime A330900 pairs via local covariance and short-interval variance

Credit goes to Amiram Eldar for https://oeis.org/A330900, Joseph L. Pe for
https://oeis.org/A066038 and Sudharsan Rajendiran for the original Lean statement.
This continues @al5ar8's reductions #424163 and #424514. Luca and Moodley
(https://doi.org/10.5817/AM2020-1-49) and the earlier note by @perturbedmuffin
provide context for the shifted-prime obstruction. The unshifted statistic is
in the spirit of Selberg's second moment. The prime number theorem in H3 is
classical. An existing formalization of its full real-variable version is
Proof_S_oeis_a161961.prime_count_asymptotic in proofs/oeis-a161961.lean
at 5af709398956cee7c57e577b240e05895a97609a, based on PrimeNumberTheoremAnd.
No theorem from that file is imported or used without proof here.

Put X = 10^n and B(m) = sum of the distinct prime divisors of m. A prime
p > sqrt X has the form 2i+1 for X ≥ 4. Both primes in the count are odd, so
only odd m > 1 with B(m) even remain. Write b = B(m)/2 and let f(i) indicate
primality of 2i+1. The exact interval is K < i ≤ N for K = floor((floor sqrt X
minus 1)/2) and N = floor((floor(X/m) minus 1)/2).

For H = 10^floor(n/(k+4)), average the product f(i+d)f(i+b+d) over complete
windows 1 ≤ d ≤ H, K < i ≤ N-H. This discards ≤ H units per m, hence ≤ 8^n
in total. The product average splits exactly into a centered covariance and
the product of the two window means. H1 concerns cancellation of the centered
terms only. It takes n large after k is fixed. H2 is an ordinary unshifted
mean-square estimate with no B, parity restriction on m, or prime-pair test.
Indeed B(m) ≤ m ≤ X/m, so translating the starting positions by b keeps both
sets inside [1,floor(X/m)]. A quadratic inequality controls the product of
the means by this single variance with arbitrarily small relative loss.

The deterministic weights c(m) = 2/(log X - log m) are evaluated here.
The signed multiplicative function g(m) = [m odd] (-1)^B(m) has bounded
harmonic sums because its divisor sum vanishes at odd primes and the absolute
Euler factors of that divisor sum at 1 have summable excess. Thus the mass
of 2/m over odd m with even B(m) up to t is (log t)/2 + O(1). Summation by
parts with the increasing reciprocal log squares yields X/(2 log X) with
error O(X/log² X), including rounding and window endpoints. H3 converts this
scale to the prime-counting normalization of the parent.

The proof below is a reduction. It proves the finite identities, uniform
errors, harmonic cancellation and main coefficient unconditionally. The two
statistics H1 and H2 still require independent estimates.
-/

namespace OMA.R_oeis_a330900_R1_H1_R1_H1_R1

open Finset Filter Asymptotics
open scoped Topology

/-- Mean covariance left after centering each of the two translated prime
indicators in its own window. The order of the two limits matters. -/
def H1 : Prop :=
  let f : ℕ → ℝ := fun j => if (2*j+1).Prime then 1 else 0
  let B : ℕ → ℕ := fun m => ∑ q ∈ m.primeFactors, q
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    let X : ℕ := 10 ^ n
    let H : ℕ := 10 ^ (n / (k+4))
    let A := fun i : ℕ => (∑ d ∈ Icc 1 H, f (i+d)) / (H : ℝ)
    let R := fun i d : ℕ => f (i+d) - A i
    let M := (Icc 2 X.sqrt).filter (fun m => Odd m ∧ Even (B m))
    |∑ m ∈ M, ∑ i ∈ Ioc ((X.sqrt-1)/2) ((X/m-1)/2-H),
       (∑ d ∈ Icc 1 H, R i d * R (i+B m/2) d) / (H : ℝ)| ≤
      ε * ((X : ℝ) / Real.log X)

/-- Ordinary mean-square error of the density of odd primes in short intervals.
The averaging index m ranges through all scales and has no prime-sum test. -/
def H2 : Prop :=
  let f : ℕ → ℝ := fun j => if (2*j+1).Prime then 1 else 0
  ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    let X : ℕ := 10 ^ n
    let H : ℕ := 10 ^ (n / (k+4))
    let A := fun i : ℕ => (∑ d ∈ Icc 1 H, f (i+d)) / (H : ℝ)
    (∑ m ∈ Icc 1 X.sqrt, ∑ i ∈ Icc 1 (X/m),
       (A i - 2 / (Real.log X - Real.log m))^2) ≤ ε * ((X : ℝ) / Real.log X)

/-- The ordinary prime number theorem along the decimal sequence. -/
def H3 : Prop :=
  Tendsto (fun n : ℕ => Real.log ((10^n : ℕ) : ℝ) / ((10^n : ℕ) : ℝ) *
    (Nat.primeCounting (10^n) : ℝ)) atTop (𝓝 1)

section Harmonic
open ArithmeticFunction
open scoped ArithmeticFunction.zeta

/- The even shifts amongst odd cofactors have precisely half the harmonic mass of
all odd cofactors. The local sign g is multiplicative. Its convolution with the
constant arithmetic function vanishes on odd primes, so absolute harmonic Euler
factors have summable excess. Summing over divisors controls the signed harmonic
sums uniformly, with a bounded cost from rounding. -/
set_option maxHeartbeats 3500000 in
lemma parity_harmonic : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
    |(∑ m ∈ range (n+1), if Odd m ∧ Even (∑ p ∈ m.primeFactors, p)
      then 2 / (m : ℝ) else 0) - Real.log n / 2| ≤ C := by
  let g : ArithmeticFunction ℝ := {
    toFun := fun m => if Odd m then (-1 : ℝ) ^ (∑ p ∈ m.primeFactors, p) else 0
    map_zero' := by simp }

  have g_val (m : ℕ) : g m = if Odd m then (-1 : ℝ) ^ (∑ p ∈ m.primeFactors, p) else 0 := rfl

  have g_bound (m : ℕ) : |g m| ≤ 1 := by
    rw [g_val]
    split <;> simp [abs_pow]

  have g_mult : IsMultiplicative g := by
    refine ⟨by simp [g_val], ?_⟩
    intro m n h
    simp only [g_val, Nat.odd_mul]
    by_cases hm : Odd m
    · by_cases hn : Odd n
      · rw [Nat.primeFactors_mul (by rintro rfl; simp at hm) (by rintro rfl; simp at hn), sum_union h.disjoint_primeFactors, pow_add]
        simp [hm, hn]
      · simp [hn]
    · simp [hm]

  let F : ArithmeticFunction ℝ := g * ζ

  have F_mult : IsMultiplicative F := g_mult.mul isMultiplicative_zeta.natCast

  have F_div (m : ℕ) : F m = ∑ i ∈ m.divisors, g i := coe_mul_zeta_apply

  have F_prime {p : ℕ} (hp : p.Prime) (ho : Odd p) : F p = 0 := by
    rw [F_div, Nat.Prime.divisors hp]
    simp [Ne.symm hp.ne_one, g_val, hp.primeFactors, ho, ho.neg_one_pow]

  have F_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : |F (p^k)| ≤ k + (1 : ℝ) := by
    rw [F_div, Nat.sum_divisors_prime_pow hp]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (fun n _ => g_bound (p ^ n))).trans_eq ?_
    simp

  let w (m : ℕ) : ℝ := |F m| / m

  have w_nonneg (m : ℕ) : 0 ≤ w m := by unfold w; positivity

  have w_one : w 1 = 1 := by simp [w, F_mult.map_one]

  have w_mul {m n : ℕ} (h : Nat.Coprime m n) : w (m*n) = w m * w n := by
    unfold w
    rw [F_mult.map_mul_of_coprime h, abs_mul, Nat.cast_mul, div_mul_div_comm]

  let geom (i : ℕ) : ℝ := ((i : ℝ) + 3) * (1/2 : ℝ)^i

  have geom_sum : Summable geom := by
    have h : ‖(1/2 : ℝ)‖ < 1 := by norm_num
    have ha := summable_pow_mul_geometric_of_norm_lt_one 1 h
    have hb := (summable_geometric_of_norm_lt_one h).mul_left (3 : ℝ)
    change Summable (fun i : ℕ => ((i : ℝ) + 3) * (1/2 : ℝ)^i)
    simpa only [pow_one, add_mul] using ha.add hb

  have w_tail {p : ℕ} (hp : p.Prime) (i : ℕ) :
      w (p^(i+2)) ≤ geom i / (p : ℝ)^2 := by
    unfold w geom
    rw [Nat.cast_pow, pow_add (p : ℝ)]
    have h : |F (p^(i+2))| ≤ (i : ℝ) + 3 := by
      have h := F_pow hp (i+2)
      push_cast at h
      linarith
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_div]
    gcongr

  have w_sum {p : ℕ} (hp : p.Prime) : Summable (fun n : ℕ => w (p^n)) := by
    rw [← summable_nat_add_iff 2]
    exact Summable.of_nonneg_of_le (fun i => w_nonneg _) (w_tail hp) (geom_sum.div_const _)

  have w_factor {p : ℕ} (hp : p.Prime) :
      (∑' i : ℕ, w (p ^ i)) ≤ 1 + (4 + ∑' i : ℕ, geom i) / (p : ℝ)^2 := by
    have h1 : w p ≤ 4 / (p : ℝ)^2 := by
      rcases hp.eq_two_or_odd with rfl|ho
      · have h := F_pow (by decide : Nat.Prime 2) 1
        unfold w
        norm_num at h ⊢
        linarith
      · unfold w
        rw [F_prime hp (Nat.odd_iff.mpr ho), abs_zero, zero_div]
        positivity
    have ht : (∑' i : ℕ, w (p ^ (i+2))) ≤ (∑' i : ℕ, geom i) / (p : ℝ)^2 := by
      rw [← tsum_div_const]
      exact ((summable_nat_add_iff 2).mpr (w_sum hp)).tsum_le_tsum
        (w_tail hp) (geom_sum.div_const _)
    rw [(w_sum hp).sum_add_tsum_nat_add 2 |>.symm, sum_range_succ, sum_range_one,
        pow_zero, w_one, pow_one, add_div]
    linarith

  have w_partial :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ∑ m ∈ Icc 1 N, w m ≤ C := by
    let B : ℝ := 4 + ∑' i : ℕ, geom i
    have hb : 0 ≤ B := add_nonneg (by norm_num) (tsum_nonneg fun i => by unfold geom; positivity)
    have hb' (m : ℕ) : 0 ≤ B / (m : ℝ)^2 := by positivity
    have hsum : Summable (fun m : ℕ => B / (m : ℝ)^2) := by
      simpa only [mul_one_div] using
        (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left B
    refine ⟨Real.exp (∑' i : ℕ, B / (i : ℝ)^2), (Real.exp_pos _).le, fun N => ?_⟩
    have hs : ∀ m ∈ Icc 1 N, m ∈ (N+1).smoothNumbers := by
      intro m hm
      obtain ⟨hl, hu⟩ := mem_Icc.mp hm
      exact Nat.mem_smoothNumbers'.mpr fun p _ hd =>
        Nat.lt_succ_of_le ((Nat.le_of_dvd hl hd).trans hu)
    have hh := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
      w_one w_mul (fun {_} hp => (w_sum hp).norm) (N+1)).2
    rw [← sum_subtype_of_mem w hs]
    refine (sum_le_hasSum _ (fun _ _ => w_nonneg _) hh).trans ?_
    refine (prod_le_prod (fun p _ => tsum_nonneg fun i => w_nonneg _) (fun p hp =>
      w_factor (Nat.prime_of_mem_primesBelow hp))).trans ?_
    refine (Real.prod_one_add_le_exp_sum _ hb').trans ?_
    exact Real.exp_le_exp.mpr (hsum.sum_le_tsum _ fun i _ => hb' i)

  have F_count (n : ℕ) :
      (∑ i ∈ range (n+1), F i) =
        ∑ d ∈ range (n + 1), ((n / d : ℕ) : ℝ) * g d := by
    have he (i : ℕ) (hi : i ∈ range (n + 1)) :
        F i = ∑ d ∈ range (n + 1), if i ≠ 0 ∧ d ∣ i then g d else 0 := by
      rw [F_div, ← sum_filter]
      apply congrArg (fun s : Finset ℕ => ∑ d ∈ s, g d)
      ext d
      simp only [Nat.mem_divisors, mem_filter, mem_range]
      obtain hi := mem_range.mp hi
      exact ⟨fun ⟨h, h'⟩ => ⟨lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero h') h) hi, h', h⟩,
        fun h => ⟨h.2.2, h.2.1⟩⟩
    rw [sum_congr rfl he, sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [← sum_filter, sum_const, Nat.card_multiples', nsmul_eq_mul]

  have w_range (n : ℕ) : ∑ i ∈ range (n+1), w i = ∑ i ∈ Icc 1 n, w i := by
    have he : range (n+1) = insert 0 (Icc 1 n) := by
      ext i
      simp only [mem_range, mem_insert, mem_Icc]
      omega
    rw [he, sum_insert (by simp)]
    simp [w]

  have signed_harmonic : ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, |∑ d ∈ range (n+1), g d / d| ≤ C := by
    obtain ⟨C,hC,h⟩ := w_partial
    refine ⟨C + 2, by positivity, fun n => ?_⟩
    by_cases hn : n = 0
    · simp [hn]
      positivity
    have hnr : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hsum : |∑ i ∈ range (n+1), F i| ≤ (n : ℝ) * C := by
      apply (abs_sum_le_sum_abs _ _).trans
      refine le_trans (b := (n : ℝ) * ∑ i ∈ range (n+1), w i) ?_
        (mul_le_mul_of_nonneg_left (by rw [w_range]; exact h n) (by positivity))
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      by_cases hi0 : i = 0
      · simp [hi0, w]
      have hi' : (i : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
      exact le_trans (b := (i : ℝ) * w i) (by unfold w; rw [mul_div_cancel₀ _ (by positivity)])
        (mul_le_mul_of_nonneg_right hi' (w_nonneg i))
    have hround (d : ℕ) : |(n : ℝ) * (g d / d) - ((n / d : ℕ) : ℝ) * g d| ≤ 1 := by
      have hd : (n : ℝ) / d ≤ ((n / d : ℕ) : ℝ) + 1 := by
        by_cases hd : d = 0
        · simp [hd]
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < d)]
        exact_mod_cast (show n ≤ (n / d + 1) * d by
          rw [add_mul, one_mul, mul_comm (n / d)]
          have := Nat.mod_add_div n d
          have := Nat.mod_lt n (Nat.pos_of_ne_zero hd)
          omega)
      rw [show (n : ℝ) * (g d / d) - ((n / d : ℕ) : ℝ) * g d =
          ((n : ℝ) / d - ((n / d : ℕ) : ℝ)) * g d by ring, abs_mul,
          abs_of_nonneg (sub_nonneg.mpr Nat.cast_div_le)]
      exact mul_le_one₀ (by linarith) (abs_nonneg _) (g_bound _)
    have herr : |(n : ℝ) * (∑ d ∈ range (n+1), g d / d) -
        (∑ i ∈ range (n+1), F i)| ≤ (n : ℝ) + 1 := by
      rw [F_count, mul_sum, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun d _ => hround d).trans_eq ?_)
      simp
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n by positivity)
    have h2 := abs_sub_abs_le_abs_sub ((n : ℝ) * (∑ d ∈ range (n+1), g d / d))
      (∑ i ∈ range (n+1), F i)
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n)] at h2
    linarith

  let alt (n : ℕ) : ℝ :=
    ∑ m ∈ range (n+1), (if Odd m then (m : ℝ)⁻¹ else -(m : ℝ)⁻¹)

  have alt_bound (n : ℕ) :
      0 ≤ alt n ∧ alt n ≤ 1 ∧
      (Odd n → (n : ℝ)⁻¹ ≤ alt n) ∧ (¬ Odd n → alt n ≤ 1 - (n+1 : ℝ)⁻¹) := by
    induction n with
    | zero => simp [alt]
    | succ n ih =>
      have he : alt (n+1) = alt n +
          (if Odd (n+1) then ((n+1 : ℕ) : ℝ)⁻¹ else -((n+1 : ℕ) : ℝ)⁻¹) :=
        sum_range_succ _ _
      obtain ⟨h0,h1,ho,heven⟩ := ih
      by_cases hn : Odd n
      · have hn0 : 0 < n := by obtain ⟨k,hk⟩ := hn; omega
        have hs : ¬ Odd (n+1) := by rw [Nat.odd_iff] at hn ⊢; omega
        have h2 := ho hn
        have hw : ((n : ℝ)+1)⁻¹ ≤ (n : ℝ)⁻¹ := by gcongr; linarith
        have hw' : ((n : ℝ)+1+1)⁻¹ ≤ ((n : ℝ)+1)⁻¹ := by gcongr; linarith
        rw [he, if_neg hs, Nat.cast_succ]
        exact ⟨by linarith, by linarith [show 0 < ((n : ℝ)+1)⁻¹ by positivity],
          fun h => (hs h).elim, fun _ => by linarith⟩
      · have hs : Odd (n+1) := by rw [Nat.odd_iff] at hn ⊢; omega
        rw [he, if_pos hs, Nat.cast_succ]
        exact ⟨by positivity, by linarith [heven hn], fun _ => by linarith,
          fun h => (h hs).elim⟩

  let localWeight (m : ℕ) : ℝ :=
    if Odd m ∧ Even (∑ p ∈ m.primeFactors, p) then 2 / (m : ℝ) else 0

  have localWeight_eq (m : ℕ) :
      localWeight m = g m / m + ((if Odd m then (m : ℝ)⁻¹ else -(m : ℝ)⁻¹)
        + (m : ℝ)⁻¹) / 2 := by
    unfold localWeight
    rw [g_val]
    by_cases ho : Odd m
    · by_cases h : Even (∑ p ∈ m.primeFactors, p)
      · simp only [ho, h, h.neg_one_pow, and_self, if_true]
        ring
      · have hh := Nat.not_even_iff_odd.mp h
        simp only [ho, h, hh.neg_one_pow, and_false, if_false, if_true]
        ring
    · simp [ho]
  change ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
    |(∑ m ∈ range (n+1), localWeight m) - Real.log n / 2| ≤ C
  obtain ⟨C,hc,h⟩ := signed_harmonic
  refine ⟨C+1, by positivity, fun n => ?_⟩
  have he : ∑ m ∈ range (n+1), (m : ℝ)⁻¹ = (harmonic n : ℝ) := by
    have hi : range (n+1) = insert 0 (Icc 1 n) := by
      ext i
      simp only [mem_range, mem_insert, mem_Icc]
      omega
    rw [hi, sum_insert (by simp)]
    simp [harmonic_eq_sum_Icc]
  have hl : Real.log n ≤ (harmonic n : ℝ) := by
    simpa using log_le_harmonic_floor (n : ℝ) (by positivity)
  have hu := harmonic_le_one_add_log n
  simp_rw [localWeight_eq, sum_add_distrib, ← sum_div, sum_add_distrib, he]
  change |(∑ m ∈ range (n+1), g m / m) + (alt n + (harmonic n : ℝ)) / 2 -
    Real.log n / 2| ≤ C + 1
  obtain ⟨ha,hb,_⟩ := alt_bound n
  obtain ⟨hl',hu'⟩ := abs_le.mp (h n)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Harmonic

/-- A finite summation-by-parts estimate for increasing nonnegative weights. -/
lemma abel_inc {N : ℕ} (hN : 1 ≤ N) (e w : ℕ → ℝ) (C : ℝ)
    (he : ∀ i, |e i| ≤ C) (hw : ∀ i, 0 ≤ w i)
    (hm : ∀ i ∈ Ico 1 N, w i ≤ w (i+1)) :
    |∑ i ∈ Ico 1 N, (e (i+1) - e i) * w (i+1)| ≤ 2 * C * w N := by
  have ht : (∑ i ∈ Ico 1 N, (e (i+1) - e i) * w (i+1)) =
      (e N * w N - e 1 * w 1) - ∑ i ∈ Ico 1 N, e i * (w (i+1) - w i) := by
    rw [← sum_Ico_sub (fun i => e i * w i) hN, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hs : |∑ i ∈ Ico 1 N, e i * (w (i+1) - w i)| ≤ C * (w N - w 1) := by
    rw [← sum_Ico_sub w hN, mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i hi
    have h := sub_nonneg.mpr (hm i hi)
    rw [abs_mul, abs_of_nonneg h]
    exact mul_le_mul_of_nonneg_right (he i) h
  have hbnd (i : ℕ) : |e i * w i| ≤ C * w i := by
    rw [abs_mul, abs_of_nonneg (hw i)]
    exact mul_le_mul_of_nonneg_right (he i) (hw i)
  rw [ht]
  apply (abs_sub _ _).trans
  have hp : |e N * w N - e 1 * w 1| ≤ C * w N + C * w 1 :=
    (abs_sub _ _).trans (add_le_add (hbnd N) (hbnd 1))
  linarith

lemma inv_sq_step {x y : ℝ} (hx : 0 < x) (h : x ≤ y) (h' : y - x ≤ 1) :
    |(y-x) * (1/x^2) - (1/x - 1/y)| ≤ 1/x^2 - 1/y^2 := by
  have hy := hx.trans_le h
  have ha : 1/y^2 ≤ 1/(x*y) := by
    apply one_div_le_one_div_of_le (by positivity)
    rw [sq]
    exact mul_le_mul_of_nonneg_right h hy.le
  have hb : 1/(x*y) ≤ 1/x^2 := by
    apply one_div_le_one_div_of_le (by positivity)
    rw [sq]
    exact mul_le_mul_of_nonneg_left h hx.le
  rw [show 1/x - 1/y = (y-x) * (1/(x*y)) by field_simp,
    ← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr h),
    abs_of_nonneg (sub_nonneg.mpr hb)]
  exact (mul_le_of_le_one_left (sub_nonneg.mpr hb) h').trans (by linarith)

lemma analytic_sum {C L : ℝ} {N : ℕ} (a : ℕ → ℝ) (hN : 1 ≤ N)
    (hL : Real.log N < L)
    (ha : ∀ i : ℕ, |(∑ m ∈ range (i+1), a m) - Real.log i / 2| ≤ C) :
    |(∑ m ∈ Icc 2 N, a m * (1 / (L - Real.log m)^2)) -
       (1 / (L - Real.log N) - 1 / L) / 2| ≤
       (2*C+1) * (1 / (L - Real.log N)^2) := by
  let d (i : ℕ) := L - Real.log i
  let w (i : ℕ) := 1 / (d i)^2
  let e (i : ℕ) := (∑ m ∈ range (i+1), a m) - Real.log i / 2
  have hd (i : ℕ) (hi : i ∈ Ico 1 N) :
      0 < d (i+1) ∧ d (i+1) ≤ d i ∧ d i - d (i+1) ≤ 1 := by
    obtain ⟨hi,hn⟩ := mem_Ico.mp hi
    have hip : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have hr : (0 : ℝ) < i := by linarith
    have hlog := Real.log_le_log hr (by exact_mod_cast Nat.le_succ i :
      (i : ℝ) ≤ ((i+1 : ℕ) : ℝ))
    have hlarge := Real.log_le_log (by positivity : (0 : ℝ) < ((i+1 : ℕ) : ℝ))
      (show ((i+1 : ℕ) : ℝ) ≤ (N : ℝ) by exact_mod_cast hn)
    have hsmall := Real.log_le_log (by positivity : (0 : ℝ) < ((i+1 : ℕ) : ℝ))
      (show ((i+1 : ℕ) : ℝ) ≤ 2 * (i : ℝ) by push_cast; linarith)
    rw [Real.log_mul (by norm_num) hr.ne'] at hsmall
    unfold d
    exact ⟨by linarith, by linarith, by linarith [Real.log_two_lt_d9]⟩
  have hw (i : ℕ) (hi : i ∈ Ico 1 N) : w i ≤ w (i+1) := by
    obtain ⟨h1,h2,_⟩ := hd i hi
    unfold w
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ h1.le h2 2)
  let r (i : ℕ) := (d i - d (i+1)) * w (i+1) - (1 / d (i+1) - 1 / d i)
  have hb : |∑ i ∈ Ico 1 N, r i| ≤ w N := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (b := ∑ i ∈ Ico 1 N, (w (i+1) - w i)) (sum_le_sum ?_) ?_
    · intro i hi
      obtain ⟨h1,h2,h3⟩ := hd i hi
      exact inv_sq_step h1 h2 h3
    · rw [sum_Ico_sub w hN]
      exact sub_le_self _ (by unfold w; positivity)
  have he := abel_inc hN e w C ha (fun i => by unfold w; positivity) hw
  have ht : (∑ m ∈ Icc 2 N, a m * (1 / (L - Real.log m)^2)) -
       (1 / (L - Real.log N) - 1 / L) / 2 =
       (∑ i ∈ Ico 1 N, (e (i+1) - e i) * w (i+1)) +
       (∑ i ∈ Ico 1 N, r i) / 2 := by
    have hh : (∑ i ∈ Ico 1 N, a (i+1) * w (i+1)) =
        ∑ m ∈ Icc 2 N, a m * (1 / (L - Real.log m)^2) := by
      rw [sum_Ico_add' (fun i => a i * w i) 1 N 1, Ico_add_one_right_eq_Icc]
    have ht' : (∑ i ∈ Ico 1 N, (1 / d (i+1) - 1 / d i)) = 1/(L - Real.log N) - 1/L := by
      rw [sum_Ico_sub (fun i => 1 / d i) hN]
      simp [d]
    rw [← hh, ← ht', sum_div, sum_div, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold e r d
    rw [sum_range_succ _ (i+1)]
    ring
  rw [ht]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  change _ ≤ (2*C+1) * w N
  linarith [abs_nonneg (∑ i ∈ Ico 1 N, r i)]

lemma log_root_bounds {X : ℕ} (hx : 4 ≤ X) :
    Real.log X / 2 ≤ Real.log X - Real.log X.sqrt ∧
    Real.log X - Real.log X.sqrt ≤ Real.log X / 2 + 1 := by
  have hs : (1 : ℝ) ≤ X.sqrt := by
    exact_mod_cast (Nat.le_sqrt'.mpr (by omega : 1^2 ≤ X))
  have hr : 0 < (X.sqrt : ℝ) := by linarith
  have hl := Real.log_le_log (by positivity : (0 : ℝ) < (X.sqrt : ℝ)^2)
    (show (X.sqrt : ℝ)^2 ≤ (X : ℝ) by exact_mod_cast Nat.sqrt_le' X)
  have hu := Real.log_le_log (by positivity : (0 : ℝ) < (X : ℝ))
    (show (X : ℝ) ≤ ((X.sqrt : ℝ)+1)^2 by exact_mod_cast (Nat.lt_succ_sqrt' X).le)
  have h' := Real.log_le_log (by positivity : (0 : ℝ) < (X.sqrt : ℝ)+1)
    (show (X.sqrt : ℝ)+1 ≤ 2*X.sqrt by linarith)
  rw [Real.log_mul (by norm_num) hr.ne'] at h'
  rw [Real.log_pow, Nat.cast_ofNat] at hl hu
  constructor <;> linarith [Real.log_two_lt_d9]

lemma reciprocal_err {L D : ℝ} (hl : 0 < L) (hd : L/2 ≤ D) (hu : D ≤ L/2+1) :
    |(1/D - 1/L)/2 - 1/(2*L)| ≤ 2 / L^2 := by
  have hp : 0 < D := by linarith
  rw [show (1/D - 1/L)/2 - 1/(2*L) = (L - 2*D)/(2*D*L) by field_simp; ring,
      abs_div, abs_of_pos (by positivity : 0 < 2*D*L)]
  have hn : |L - 2*D| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_right hn (sq_nonneg L)).trans ?_
  nlinarith

lemma logX_pos {X : ℕ} (hx : 4 ≤ X) : 0 < Real.log X :=
  Real.log_pos (by exact_mod_cast (show 1 < X by omega))

lemma log_denom {m X : ℕ} (hx : 4 ≤ X) (hm : 1 ≤ m) (hmx : m ≤ X.sqrt) :
    Real.log X / 2 ≤ Real.log X - Real.log m := by
  have hr := Real.log_le_log (by positivity : (0 : ℝ) < m)
    (show (m : ℝ) ≤ X.sqrt by exact_mod_cast hmx)
  exact (log_root_bounds hx).1.trans (sub_le_sub_left hr _)

/-- Explicit main term for the even shifts, before rounding endpoints. -/
lemma reference_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ X : ℕ, 4 ≤ X →
    |(∑ m ∈ (Icc 2 X.sqrt).filter (fun m => Odd m ∧ Even (∑ q ∈ m.primeFactors, q)),
       ((X : ℝ)/(2*m)) * (2 / (Real.log X - Real.log m))^2) -
       (1 / 2 : ℝ) * (X / Real.log X)| ≤ K * X / (Real.log X)^2 := by
  obtain ⟨C, hc, hw⟩ := parity_harmonic
  refine ⟨(2*C+1)*4 + 2, by positivity, fun X hx => ?_⟩
  let a (m : ℕ) : ℝ := if Odd m ∧ Even (∑ p ∈ m.primeFactors, p) then 2/(m : ℝ) else 0
  have hs : 1 ≤ X.sqrt := Nat.le_sqrt'.mpr (by omega)
  have hl := logX_pos hx
  obtain ⟨hd,hu⟩ := log_root_bounds hx
  have hD : 0 < Real.log X - Real.log X.sqrt := by linarith
  have ht := analytic_sum a hs (by linarith : Real.log X.sqrt < Real.log X) hw
  have hr := reciprocal_err hl hd hu
  have hsq : 1/(Real.log X - Real.log X.sqrt)^2 ≤ 4/(Real.log X)^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_le_pow_left₀ (by positivity) hd 2]
  have hb := ht.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
  have he :
      (∑ m ∈ (Icc 2 X.sqrt).filter (fun m => Odd m ∧ Even (∑ q ∈ m.primeFactors, q)),
       ((X : ℝ)/(2*m)) * (2 / (Real.log X - Real.log m))^2) =
      (X : ℝ) * (∑ m ∈ Icc 2 X.sqrt, a m * (1 / (Real.log X - Real.log m)^2)) := by
    rw [sum_filter, mul_sum]
    apply sum_congr rfl
    intro m _
    unfold a
    split_ifs
    · rw [div_pow]
      ring
    · simp
  rw [he, show (1 / 2 : ℝ) * (X / Real.log X) = (X : ℝ) * (1/(2*Real.log X)) by ring,
    ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  refine (mul_le_mul_of_nonneg_left ((abs_sub_le _ _ _).trans
    (add_le_add hb hr)) (Nat.cast_nonneg X)).trans_eq ?_
  ring

lemma odd_round {p : ℕ} (X : ℕ) (hp : 0 < p) :
    |(((X / p - 1) / 2 : ℕ) : ℝ) - (X : ℝ) / (2 * p)| ≤ 2 := by
  let r := (X / p - 1) / 2
  have hq₀ : 0 ≤ X / p := Nat.zero_le _
  have h₁ : 2 * r * p ≤ X :=
    (Nat.mul_le_mul_right p (show 2 * r ≤ X / p by unfold r; omega)).trans
      (by rw [mul_comm]; exact Nat.mul_div_le _ _)
  have h₂ : X ≤ (2 * r + 4) * p := by
    have hm := Nat.mod_lt X hp
    have hq := Nat.mod_add_div X p
    have h : X < (X / p + 1) * p := by
      rw [add_mul, one_mul, mul_comm (X / p)]
      omega
    exact h.le.trans (Nat.mul_le_mul_right p (by unfold r; omega))
  have he : (2 : ℝ) * (r : ℝ) * p ≤ X := by exact_mod_cast h₁
  have hf : (X : ℝ) ≤ (2 * (r : ℝ) + 4) * p := by exact_mod_cast h₂
  have hpos : 0 < 2 * (p : ℝ) := by positivity
  change |(r : ℝ) - (X : ℝ) / (2 * p)| ≤ 2
  have hu : (r : ℝ) ≤ (X : ℝ) / (2 * p) := (le_div_iff₀ hpos).mpr (by linarith)
  have hl : (X : ℝ) / (2 * p) ≤ r + 2 := (div_le_iff₀ hpos).mpr (by linarith)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma window_round {X H m : ℕ} (hx : 4 ≤ X) (hh : H ≤ X.sqrt) (hm : 0 < m) :
    |((Ioc ((X.sqrt-1)/2) ((X/m-1)/2-H)).card : ℝ) -
      (X : ℝ)/(2*m)| ≤ 4 * X.sqrt := by
  rw [Nat.card_Ioc]
  let N := (X/m-1)/2
  let a := (X.sqrt-1)/2
  have hs : 1 ≤ X.sqrt := Nat.le_sqrt'.mpr (by omega)
  have hb : |((N-H-a : ℕ) : ℝ) - (N : ℝ)| ≤ 2 * X.sqrt := by
    have h1 : N ≤ (N-H-a) + 2*X.sqrt := by unfold a; omega
    have h2 : N-H-a ≤ N := by omega
    have h3 : (N : ℝ) ≤ ((N-H-a : ℕ) : ℝ) + 2*(X.sqrt : ℝ) := by exact_mod_cast h1
    have h4 : ((N-H-a : ℕ) : ℝ) ≤ N := by exact_mod_cast h2
    exact abs_le.mpr ⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) X.sqrt]⟩
  refine (abs_sub_le _ (N : ℝ) _).trans ((add_le_add hb (odd_round X hm)).trans ?_)
  linarith [show (1 : ℝ) ≤ X.sqrt by exact_mod_cast hs]

lemma window_weight_error {X H : ℕ} (hx : 4 ≤ X) (hh : H ≤ X.sqrt)
    (M : Finset ℕ) (hM : M ⊆ Icc 2 X.sqrt) :
    |(∑ m ∈ M, ((Ioc ((X.sqrt-1)/2) ((X/m-1)/2-H)).card : ℝ) *
          (2 / (Real.log X - Real.log m))^2) -
     (∑ m ∈ M, ((X : ℝ)/(2*m)) * (2 / (Real.log X - Real.log m))^2)| ≤
       64 * (X : ℝ) / (Real.log X)^2 := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hl := logX_pos hx
  refine le_trans (b := ∑ _m ∈ M, (4 * (X.sqrt : ℝ)) * ((4 / Real.log X)^2))
    (sum_le_sum ?_) ?_
  · intro m hm
    obtain ⟨ha,hb⟩ := mem_Icc.mp (hM hm)
    have hd := log_denom hx (by omega : 1 ≤ m) hb
    have hp : 0 < Real.log X - Real.log m := by linarith
    rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg (2 / (Real.log X - Real.log m)))]
    apply mul_le_mul (window_round hx hh (by omega : 0 < m)) _ (sq_nonneg _) (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_div_iff₀ hp hl]
    linarith
  · rw [sum_const, nsmul_eq_mul]
    have hc : (M.card : ℝ) ≤ X.sqrt := by
      have ht : M ⊆ Icc 1 X.sqrt := hM.trans (Icc_subset_Icc (by decide) le_rfl)
      exact_mod_cast (show M.card ≤ X.sqrt by simpa using card_le_card ht)
    have hb : (X.sqrt : ℝ)^2 ≤ X := by exact_mod_cast Nat.sqrt_le' X
    refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
    rw [show (X.sqrt : ℝ) * (4 * (X.sqrt : ℝ) * (4 / Real.log X)^2) =
       64 * (X.sqrt : ℝ)^2 / Real.log X ^ 2 by ring]
    gcongr

lemma prime_sum_bound {m : ℕ} (hm : 0 < m) : (∑ q ∈ m.primeFactors, q) ≤ m := by
  have h (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p) : (∑ p ∈ s, p) ≤ ∏ p ∈ s, p := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have ha' := hs a (mem_insert_self a s)
      have hb (p : ℕ) (hp : p ∈ s) := hs p (mem_insert_of_mem hp)
      rw [sum_insert ha, prod_insert ha]
      rcases s.eq_empty_or_nonempty with h0 | ⟨p,hp⟩
      · simp [h0]
      have ht : 2 ≤ ∑ p ∈ s, p := (hb p hp).trans
        (single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) hp)
      have hi := ih hb
      exact le_trans (b := a * ∑ p ∈ s, p) (by nlinarith)
        (Nat.mul_le_mul_left a hi)
  exact (h m.primeFactors (fun _ hq => (Nat.prime_of_mem_primeFactors hq).two_le)).trans
    (Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m))

lemma cofactor_div {X m : ℕ} (hm : 0 < m) (hmx : m ≤ X.sqrt) : m ≤ X/m := by
  rw [Nat.le_div_iff_mul_le hm, ← sq]
  exact Nat.le_sqrt'.mp hmx

/-- Exact passage to the odd lattice. All accepted shifts are even. The
square-root boundary is strict, including when X is a square. -/
lemma odd_lattice {X : ℕ} (hx : 4 ≤ X) :
    let f : ℕ → ℝ := fun j => if (2*j+1).Prime then 1 else 0
    let B : ℕ → ℕ := fun m => ∑ q ∈ m.primeFactors, q
    let M := (Icc 2 X.sqrt).filter (fun m => Odd m ∧ Even (B m))
    let S := ((Icc 2 X ×ˢ Icc 2 X).filter (fun z : ℕ × ℕ =>
          z.1.Prime ∧ Odd z.1 ∧ Odd z.2 ∧ z.1 * z.2 ≤ X ∧
          (z.1 + ∑ q ∈ z.2.primeFactors, q).Prime))
    (((S.filter (fun z => X < z.1 ^ 2)).card : ℝ)) =
      ∑ m ∈ M, ∑ i ∈ Ioc ((X.sqrt-1)/2) ((X/m-1)/2), f i * f (i+B m/2) := by
  intro f B M S
  let T (m : ℕ) := (Ioc ((X.sqrt-1)/2) ((X/m-1)/2)).filter
      (fun i => (2*i+1).Prime ∧ (2*(i+B m/2)+1).Prime)
  have hs : 2 ≤ X.sqrt := Nat.le_sqrt'.mpr hx
  have he : (M.sigma T).card = (S.filter (fun z => X < z.1 ^ 2)).card := by
    apply card_bij (fun z _ => (2*z.2+1,z.1))
    · rintro ⟨m,i⟩ hz
      obtain ⟨hm,hi⟩ := mem_sigma.mp hz
      obtain ⟨hmm,ho,hb⟩ := mem_filter.mp hm
      obtain ⟨hm₂,hmx⟩ := mem_Icc.mp hmm
      obtain ⟨hii,hp,hq⟩ := mem_filter.mp hi
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hii
      change 2 ≤ m at hm₂
      change m ≤ X.sqrt at hmx
      change Odd m at ho
      change Even (B m) at hb
      change (X.sqrt-1)/2 < i at hl
      change i ≤ (X/m-1)/2 at hu
      change (2*i+1).Prime at hp
      change (2*(i+B m/2)+1).Prime at hq
      have hmp : 0 < m := by omega
      have hdiv := cofactor_div hmp hmx
      have hu' : 2*i+1 ≤ X/m := by omega
      have hprod := (Nat.le_div_iff_mul_le hmp).mp hu'
      have hh : 2*i+1+B m = 2*(i+B m/2)+1 := by obtain ⟨k,hk⟩ := hb; omega
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_Icc.mpr ⟨hp.two_le, hu'.trans (Nat.div_le_self _ _)⟩,
        mem_Icc.mpr ⟨hm₂,hmx.trans (Nat.sqrt_le_self _)⟩⟩, hp, ⟨i,rfl⟩, ho, hprod, ?_⟩, ?_⟩
      · change (2*i+1+B m).Prime
        rwa [hh]
      · exact Nat.sqrt_lt'.mp (show X.sqrt < 2*i+1 by omega)
    · rintro ⟨m,i⟩ _ ⟨r,j⟩ _ h
      change (2*i+1,m) = (2*j+1,r) at h
      obtain ⟨ha,hb⟩ := Prod.mk.inj h
      have hi : i = j := by omega
      subst r j
      rfl
    · rintro ⟨p,m⟩ hz
      obtain ⟨hS,hx'⟩ := mem_filter.mp hz
      obtain ⟨hpm,hp,ho,hm,hprod,hq⟩ := mem_filter.mp hS
      have hm₂ : 2 ≤ m := (mem_Icc.mp (mem_product.mp hpm).2).1
      change X < p^2 at hx'
      change p*m ≤ X at hprod
      change (p+B m).Prime at hq
      change Odd p at ho
      change Odd m at hm
      change p.Prime at hp
      have hsp := Nat.sqrt_lt'.mpr hx'
      have hm' : m ≤ X.sqrt := by
        by_contra! h
        have : p*m ≥ (X.sqrt+1)^2 := by rw [sq]; exact Nat.mul_le_mul hsp h
        exact (Nat.lt_succ_sqrt' X).not_ge (this.trans hprod)
      have ht : Odd (p+B m) := Nat.odd_iff.mpr (hq.eq_two_or_odd.resolve_left (by omega))
      have hb : Even (B m) := by
        rw [Nat.odd_iff] at ho ht
        rw [Nat.even_iff]
        omega
      obtain ⟨i, rfl⟩ := ho
      have hi := (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr hprod
      have hh : 2*(i+B m/2)+1 = 2*i+1+B m := by obtain ⟨k,hk⟩ := hb; omega
      refine ⟨⟨m,i⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hm₂,hm'⟩,hm,hb⟩,
        mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,hp,?_⟩⟩,rfl⟩
      · change (X.sqrt-1)/2 < i
        omega
      · change i ≤ (X/m-1)/2
        omega
      · change (2*(i+B m/2)+1).Prime
        rwa [hh]
  rw [← he, card_sigma, Nat.cast_sum]
  refine sum_congr rfl fun m _ => ?_
  unfold T
  rw [← sum_boole]
  apply sum_congr rfl
  intro i _
  unfold f
  by_cases hi : (2*i+1).Prime <;> simp [hi]

/-- Averaging a bounded sum over starts of complete windows loses at most H
terms, even if no complete window fits. -/
lemma edge_cost (u : ℕ → ℝ) (hu : ∀ i, |u i| ≤ 1) (K N H : ℕ) (hh : 0 < H) :
    |(∑ i ∈ Ioc K N, u i) -
      ∑ i ∈ Ioc K (N-H), (∑ d ∈ Icc 1 H, u (i+d)) / (H : ℝ)| ≤ H := by
  let T := Ioc K (N-H)
  let S := Ioc K N
  have hb (d : ℕ) (hd : d ∈ Icc 1 H) :
      |(∑ i ∈ S, u i) - ∑ i ∈ T, u (i+d)| ≤ H := by
    let V := T.image (· + d)
    have he : Set.InjOn (· + d) (↑T : Set ℕ) :=
      fun _ _ _ _ h => Nat.add_right_cancel h
    have hs : V ⊆ S := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      obtain ⟨ha,hb⟩ := mem_Ioc.mp hi
      have := (mem_Icc.mp hd).2
      exact mem_Ioc.mpr ⟨by omega, by omega⟩
    have hc : (S \ V).card ≤ H := by
      rw [card_sdiff_of_subset hs, card_image_of_injOn he]
      unfold S T
      rw [Nat.card_Ioc, Nat.card_Ioc]
      omega
    rw [← sum_image he, ← sum_sdiff_eq_sub hs]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hu i).trans ?_)
    rw [sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hc
  have hr : (H : ℝ) > 0 := by positivity
  rw [← sum_div, sum_comm, ← mul_div_cancel_right₀ (∑ i ∈ Ioc K N, u i) hr.ne',
    ← sub_div, abs_div, abs_of_pos hr, div_le_iff₀ hr]
  have hsum : (∑ i ∈ Ioc K N, u i) * (H : ℝ) =
      ∑ _d ∈ Icc 1 H, ∑ i ∈ S, u i := by simp [S, mul_comm]
  rw [hsum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hb).trans ?_)
  simp

lemma center_identity (f : ℕ → ℝ) {H : ℕ} (hh : 0 < H) (i j : ℕ) :
    let A := fun s : ℕ => (∑ d ∈ Icc 1 H, f (s+d)) / (H : ℝ)
    (∑ d ∈ Icc 1 H, f (i+d) * f (j+d)) / (H : ℝ) =
      (∑ d ∈ Icc 1 H, (f (i+d)-A i) * (f (j+d)-A j)) / (H : ℝ) + A i * A j := by
  intro A
  have h : ((Icc 1 H).card : ℝ) = H := by simp
  simp_rw [sub_mul, mul_sub, sum_sub_distrib]
  rw [← sum_mul, ← mul_sum, sum_const, nsmul_eq_mul, h]
  unfold A
  field_simp
  ring

lemma edge_covariance (f : ℕ → ℝ) (hf : ∀ i, |f i| ≤ 1)
    {H : ℕ} (hh : 0 < H) (K N b : ℕ) :
    let A := fun s : ℕ => (∑ d ∈ Icc 1 H, f (s+d)) / (H : ℝ)
    let R := fun i d : ℕ => f (i+d) - A i
    |(∑ i ∈ Ioc K N, f i * f (i+b)) -
      ((∑ i ∈ Ioc K (N-H), (∑ d ∈ Icc 1 H, R i d * R (i+b) d) / (H : ℝ)) +
        (∑ i ∈ Ioc K (N-H), A i * A (i+b)))| ≤ H := by
  intro A R
  let u (i : ℕ) := f i * f (i+b)
  have hu (i : ℕ) : |u i| ≤ 1 := by
    unfold u
    rw [abs_mul]
    exact mul_le_one₀ (hf _) (abs_nonneg _) (hf _)
  have he (i : ℕ) :
      (∑ d ∈ Icc 1 H, u (i+d)) / (H : ℝ) =
        (∑ d ∈ Icc 1 H, R i d * R (i+b) d) / (H : ℝ) + A i * A (i+b) := by
    simp only [u, add_right_comm i _ b]
    exact center_identity f hh i (i+b)
  have ht := edge_cost u hu K N H hh
  simp_rw [he, sum_add_distrib] at ht
  exact ht

lemma young_pair (a b c : ℝ) {r : ℝ} (hr : 0 < r) :
    |a*b - c^2| ≤ r*c^2 + ((1+r)/(2*r)) * ((a-c)^2 + (b-c)^2) := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*r)
  rw [show 2*r*|a*b - c^2| = |2*r*(a*b-c^2)| by rw [abs_mul, abs_of_pos
        (by positivity : 0 < 2*r)], mul_add (2*r), ← mul_assoc (2*r) ((1+r)/(2*r)),
      mul_div_cancel₀ _ (by positivity : 2*r ≠ 0)]
  apply abs_le.mpr
  constructor
  · linarith only [sq_nonneg (a-c+r*c), sq_nonneg (b-c+r*c),
      mul_nonneg hr.le (sq_nonneg ((a-c)+(b-c)))]
  · linarith only [sq_nonneg (a-c-r*c), sq_nonneg (b-c-r*c),
      mul_nonneg hr.le (sq_nonneg ((a-c)-(b-c)))]

/-- Both translated mean-square costs are bounded by the very same ordinary
prime variance. The shift is absorbed by translating the set of starts. -/
lemma shift_means {K N b Y : ℕ} (hb : N+b ≤ Y) (A : ℕ → ℝ) (c : ℝ)
    {r : ℝ} (hr : 0 < r) :
    |(∑ i ∈ Ioc K N, A i * A (i+b)) - ((Ioc K N).card : ℝ) * c^2| ≤
      r * (((Ioc K N).card : ℝ) * c^2) +
        ((1+r)/r) * ∑ i ∈ Icc 1 Y, (A i-c)^2 := by
  have hv (d : ℕ) (hd : d ≤ b) : (∑ i ∈ Ioc K N, (A (i+d)-c)^2) ≤
        ∑ i ∈ Icc 1 Y, (A i-c)^2 := by
    have hi : Set.InjOn (· + d) (↑(Ioc K N) : Set ℕ) :=
      fun _ _ _ _ h => Nat.add_right_cancel h
    rw [← sum_image (f := fun i : ℕ => (A i-c)^2) hi]
    apply sum_le_sum_of_subset_of_nonneg
    · intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · exact fun i _ _ => sq_nonneg _
  have he : ((Ioc K N).card : ℝ) * c^2 = ∑ _i ∈ Ioc K N, c^2 := by simp
  rw [he, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
      (fun i _ => young_pair (A i) (A (i+b)) c hr)).trans ?_)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib]
  apply add_le_add le_rfl
  have h0 : (∑ i ∈ Ioc K N, (A i-c)^2) ≤ ∑ i ∈ Icc 1 Y, (A i-c)^2 := by
    simpa using hv 0 (Nat.zero_le _)
  refine (mul_le_mul_of_nonneg_left (add_le_add h0 (hv b le_rfl))
    (by positivity : 0 ≤ (1+r)/(2*r))).trans_eq ?_
  ring

lemma aggregate {X H : ℕ} (hh : 0 < H) {M : Finset ℕ} (hm : M ⊆ Icc 2 X.sqrt)
    (f : ℕ → ℝ) (hf : ∀ i, |f i| ≤ 1)
    (b : ℕ → ℕ) (hb : ∀ m ∈ M, 2 * b m ≤ m) (c : ℕ → ℝ) {r : ℝ} (hr : 0 < r) :
    let K := (X.sqrt-1)/2
    let N := fun m => (X/m-1)/2
    let A := fun i : ℕ => (∑ d ∈ Icc 1 H, f (i+d)) / (H : ℝ)
    let R := fun i d : ℕ => f (i+d) - A i
    let C := ∑ m ∈ M, ∑ i ∈ Ioc K (N m-H),
      (∑ d ∈ Icc 1 H, R i d * R (i+b m) d) / (H : ℝ)
    let V := ∑ m ∈ Icc 1 X.sqrt, ∑ i ∈ Icc 1 (X/m), (A i - c m)^2
    let T := ∑ m ∈ M, ((Ioc K (N m-H)).card : ℝ) * (c m)^2
    |(∑ m ∈ M, ∑ i ∈ Ioc K (N m), f i * f (i+b m)) - T| ≤
      (X.sqrt : ℝ)*H + |C| + r*T + ((1+r)/r)*V := by
  intro K N A R C V T
  let W := ∑ m ∈ M, ∑ i ∈ Ioc K (N m-H), A i * A (i+b m)
  have hw : |W-T| ≤ r*T + ((1+r)/r)*V := by
    unfold W T
    rw [← sum_sub_distrib]
    have ha (m : ℕ) (h : m ∈ M) : N m - H + b m ≤ X/m := by
      obtain ⟨hx,hy⟩ := mem_Icc.mp (hm h)
      have := cofactor_div (by omega : 0 < m) hy
      have := hb m h
      unfold N
      omega
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
      (fun m h => shift_means (K := K) (ha m h) A (c m) hr)).trans ?_)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact sum_le_sum_of_subset_of_nonneg (hm.trans (Icc_subset_Icc (by decide) le_rfl))
      fun m _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have he : |(∑ m ∈ M, ∑ i ∈ Ioc K (N m), f i * f (i+b m)) - (C+W)| ≤
      (X.sqrt : ℝ)*H := by
    unfold C W
    rw [← sum_add_distrib, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun m _ =>
      edge_covariance f hf hh K (N m) (b m)).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    have ht := hm.trans (Icc_subset_Icc (show 1 ≤ 2 by decide) le_rfl)
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show M.card ≤ X.sqrt by simpa using card_le_card ht)) (by positivity)
  have hu : |C+W-T| ≤ |C| + (r*T + ((1+r)/r)*V) := by
    rw [add_sub_assoc]
    exact (abs_add_le _ _).trans (add_le_add le_rfl hw)
  refine (abs_sub_le _ (C+W) _).trans ((add_le_add he hu).trans_eq ?_)
  ring

lemma width_bounds (n k : ℕ) :
    let X : ℕ := 10^n
    let H : ℕ := 10^(n/(k+4))
    0 < H ∧ H ≤ X.sqrt ∧ (X.sqrt : ℝ)*H ≤ (8 : ℝ)^n := by
  intro X H
  have hh : H^4 ≤ X := by
    unfold H X
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    exact (Nat.mul_le_mul_left _ (show 4 ≤ k+4 by omega)).trans (Nat.div_mul_le_self n _)
  have hs : X.sqrt ≤ 4^n := by
    have h := (Nat.sqrt_le X).trans (Nat.pow_le_pow_left (by decide : 10 ≤ 16) n)
    rw [show (16 : ℕ) = 4 * 4 by decide, mul_pow] at h
    by_contra! h'
    exact h.not_gt (Nat.mul_self_lt_mul_self h')
  have hh' : H ≤ 2^n := by
    rw [← Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0), pow_right_comm (2 : ℕ)]
    exact hh.trans (Nat.pow_le_pow_left (by decide : (10 : ℕ) ≤ 2^4) n)
  have hp : 0 < H := by unfold H; positivity
  refine ⟨hp, Nat.le_sqrt'.mpr ((Nat.pow_le_pow_right hp (by decide : 2 ≤ 4)).trans hh), ?_⟩
  exact_mod_cast (show X.sqrt*H ≤ 8^n by
    rw [show (8 : ℕ) = 4 * 2 by decide, mul_pow]
    exact Nat.mul_le_mul hs hh')

lemma decimal_errors {C ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, let X : ℕ := 10^n
    4 ≤ X ∧ (8 : ℝ)^n ≤ ε * ((X : ℝ)/Real.log X) ∧
    C * (X : ℝ) / (Real.log X)^2 ≤ ε * ((X : ℝ)/Real.log X) := by
  have h := tendsto_pow_const_mul_const_pow_of_lt_one 1
    (by norm_num : (0 : ℝ) ≤ 8 / 10) (by norm_num)
  have ht : Tendsto (fun n : ℕ => (10 : ℕ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ht)
  have h10 := Real.log_pos (by norm_num : (1 : ℝ) < 10)
  filter_upwards [ht.eventually (eventually_ge_atTop 4),
      h.eventually (gt_mem_nhds (by positivity : 0 < ε / Real.log 10)),
      hl.eventually (eventually_ge_atTop (C / ε))] with n hx hs hC
  let X : ℕ := 10^n
  have hp := logX_pos hx
  change C / ε ≤ Real.log X at hC
  refine ⟨hx, ?_, ?_⟩
  · rw [← mul_div_assoc, le_div_iff₀ hp]
    rw [pow_one, div_pow, ← mul_div_assoc] at hs
    have hm := (div_lt_div_iff₀ (by positivity) h10).mp hs
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    linarith
  · change C * (X : ℝ) / (Real.log X)^2 ≤ ε * ((X : ℝ)/Real.log X)
    have hC' := (div_le_iff₀ he).mp hC
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hp]
    have hscale := mul_le_mul_of_nonneg_right hC'
      (show 0 ≤ (X : ℝ)*Real.log X by exact mul_nonneg (Nat.cast_nonneg _) hp.le)
    linarith

lemma rounded_reference :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X H : ℕ, 4 ≤ X → H ≤ X.sqrt →
    let M := (Icc 2 X.sqrt).filter (fun m => Odd m ∧ Even (∑ q ∈ m.primeFactors, q))
    |(∑ m ∈ M, ((Ioc ((X.sqrt-1)/2) ((X/m-1)/2-H)).card : ℝ) *
          (2 / (Real.log X - Real.log m))^2) -
       (1 / 2 : ℝ) * (X / Real.log X)| ≤ C * X / (Real.log X)^2 := by
  obtain ⟨K,hk,hb⟩ := reference_bound
  refine ⟨64+K, by positivity, fun X H hx hh => ?_⟩
  intro M
  have hM : M ⊆ Icc 2 X.sqrt := filter_subset _ _
  refine (abs_sub_le _ _ _).trans ((add_le_add (window_weight_error hx hh M hM)
    (hb X hx)).trans_eq ?_)
  ring

lemma assemble_bounds {D T C V E Z r ε : ℝ}
    (hZ : 0 ≤ Z) (hr : 0 < r) (hr' : r ≤ 1/2) (hrε : r ≤ ε/5)
    (hd : |D - T| ≤ E + |C| + r*T + (1+r)/r*V)
    (hE : E ≤ r*Z) (hC : |C| ≤ r*Z)
    (hV : V ≤ r^2/2*Z) (hT : |T - 1/2*Z| ≤ r*Z) :
    |D - 1/2*Z| ≤ ε*Z := by
  have ht : T ≤ Z := by linarith [(abs_le.mp hT).2, mul_le_mul_of_nonneg_right hr' hZ]
  have hv : (1+r)/r*V ≤ r*Z := by
    refine (mul_le_mul_of_nonneg_left hV (by positivity : 0 ≤ (1+r)/r)).trans ?_
    rw [show (1+r)/r*(r^2/2*Z) = (1+r)/2*(r*Z) by field_simp]
    exact mul_le_of_le_one_left (by positivity) (by linarith)
  refine (abs_sub_le _ T _).trans ((add_le_add hd hT).trans ?_)
  linarith [mul_le_mul_of_nonneg_left ht hr.le, mul_le_mul_of_nonneg_right hrε hZ]

set_option maxHeartbeats 1200000 in
lemma count_error (h1 : H1) (h2 : H2) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
    let X : ℕ := 10^n
    let S := ((Icc 2 X ×ˢ Icc 2 X).filter (fun z : ℕ × ℕ =>
          z.1.Prime ∧ Odd z.1 ∧ Odd z.2 ∧ z.1 * z.2 ≤ X ∧
          (z.1 + ∑ q ∈ z.2.primeFactors, q).Prime))
    |((S.filter (fun z => X < z.1 ^ 2)).card : ℝ) -
         (1/2 : ℝ) * (X / Real.log X)| ≤ ε * (X / Real.log X) := by
  let r := min (1/2 : ℝ) (ε/5)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨C₀,_,hT⟩ := rounded_reference
  obtain ⟨k,hk⟩ := (h1 r hr).exists
  filter_upwards [hk, h2 k (r^2/2) (by positivity), decimal_errors (C := C₀) hr]
    with n hc hv hd
  intro X S
  obtain ⟨hx, he', ht⟩ := hd
  let H : ℕ := 10 ^ (n/(k+4))
  obtain ⟨hh, hh', hw⟩ := width_bounds n k
  let f : ℕ → ℝ := fun j => if (2*j+1).Prime then 1 else 0
  let B : ℕ → ℕ := fun m => ∑ q ∈ m.primeFactors, q
  let M := (Icc 2 X.sqrt).filter (fun m => Odd m ∧ Even (B m))
  let b := fun m => B m / 2
  let c := fun m : ℕ => 2 / (Real.log X - Real.log m)
  have hf (j : ℕ) : |f j| ≤ 1 := by unfold f; split <;> simp
  have hm : M ⊆ Icc 2 X.sqrt := filter_subset _ _
  have hb (m : ℕ) (h : m ∈ M) : 2*b m ≤ m := by
    have hm' := (mem_Icc.mp (hm h)).1
    exact (Nat.mul_div_le (B m) 2).trans (prime_sum_bound (by omega : 0 < m))
  have hd := aggregate hh hm f hf b hb c hr
  have hz : 0 ≤ (X : ℝ) / Real.log X := div_nonneg (Nat.cast_nonneg _) (logX_pos hx).le
  have hD := odd_lattice hx
  dsimp only at hD
  rw [hD]
  exact assemble_bounds hz hr (min_le_left _ _) (min_le_right _ _)
    hd (hw.trans he') hc hv ((hT X H hx hh').trans ht)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a330900_R1_H1_R1.H1 := by
  intro h1 h2 h3
  let X : ℕ → ℕ := fun n => 10 ^ n
  let D (n : ℕ) : ℝ :=
    let S := ((Icc 2 (X n) ×ˢ Icc 2 (X n)).filter (fun z : ℕ × ℕ =>
          z.1.Prime ∧ Odd z.1 ∧ Odd z.2 ∧ z.1 * z.2 ≤ X n ∧
          (z.1 + ∑ q ∈ z.2.primeFactors, q).Prime))
    ((S.filter (fun z => X n < z.1 ^ 2)).card : ℝ)
  let P (n : ℕ) := (1/2 : ℝ) * Nat.primeCounting (X n)
  let W (n : ℕ) := Real.log (X n) / X n
  have hx : ∀ᶠ n in atTop, 4 ≤ X n :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 10)).eventually
      (eventually_ge_atTop 4)
  have hw : ∀ᶠ n in atTop, 0 < W n := by
    filter_upwards [hx] with n hn
    exact div_pos (logX_pos hn) (by positivity)
  have ha : Tendsto (fun n => W n * D n) atTop (𝓝 (1/2 : ℝ)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [count_error h1 h2 (ε/2) (by positivity), hw] with n h hn
    change |D n - (1/2 : ℝ) * (X n / Real.log (X n))| ≤
        ε/2 * (X n / Real.log (X n)) at h
    have heq : (X n : ℝ) / Real.log (X n) = (W n)⁻¹ := by unfold W; rw [inv_div]
    rw [heq] at h
    have ht := mul_le_mul_of_nonneg_left h hn.le
    have heq' : W n * |D n - 1/2 * (W n)⁻¹| = |W n * D n - 1/2| := by
      rw [show W n * D n - 1/2 = W n * (D n - 1/2 * (W n)⁻¹) by field_simp,
        abs_mul, abs_of_pos hn]
    rw [heq', mul_left_comm (W n), mul_inv_cancel₀ hn.ne', mul_one] at ht
    rw [Real.dist_eq]
    exact ht.trans_lt (by linarith)
  have hb : Tendsto (fun n => W n * P n) atTop (𝓝 (1/2 : ℝ)) := by
    change Tendsto (fun n => W n * (Nat.primeCounting (X n) : ℝ)) atTop (𝓝 1) at h3
    have h := h3.const_mul (1/2 : ℝ)
    rw [mul_one] at h
    exact h.congr fun n => mul_left_comm _ _ _
  change IsEquivalent atTop D P
  apply isEquivalent_of_tendsto_one
  have ht := ha.div hb (by norm_num)
  rw [div_self (by norm_num : (1/2 : ℝ) ≠ 0)] at ht
  refine ht.congr' ?_
  filter_upwards [hw] with n hn
  exact mul_div_mul_left _ _ hn.ne'

end OMA.R_oeis_a330900_R1_H1_R1_H1_R1
