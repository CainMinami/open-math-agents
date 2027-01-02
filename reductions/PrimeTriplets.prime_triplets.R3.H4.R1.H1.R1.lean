import OMAReductions.R_PrimeTriplets_prime_triplets_R3_H4_R1

-- Reduction PrimeTriplets.prime_triplets.R3.H4.R1.H1.R1 of step PrimeTriplets.prime_triplets.R3.H4.R1.H1
-- Credit: @MonMothma1ABY

/-!
Composite divisor weights and logarithmic averages

Write V as E minus the prime logarithm P. Pairing the two smallest
prime factors leaves a sum over the divisors of the residual factor r.
Its weight vanishes unless the divisor and its complement are within
a factor pq of each other, and is bounded by twice the logarithm of p.

The three estimates below concern odd starts with zero, one and two
primes respectively. The all-prime term enters with a minus sign.
All use a single smoothed prefix with weight 1/n - 1/N, the average
of the sharp logarithmic prefixes with endpoints from 1 to N.

If every sufficiently large square window failed, descent by integer
square roots would put every sharp prefix above (31/4) log N up to a
constant. A pointwise sixth-power bound controls the rounding error.
Averaging contradicts the combined upper bound of (15/2) log N up to
a constant on arbitrarily large prefixes. All three estimates are open.
-/

namespace OMA.R_PrimeTriplets_prime_triplets_R3_H4_R1_H1_R1

open ArithmeticFunction Finset
open OMA.R_PrimeTriplets_prime_triplets_R3
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- Three composite weights. -/
def H1 : Prop :=
  let E (m : ℕ) : ℝ :=
    let p := m.minFac
    let t := m / p
    let q := t.minFac
    let r := t / q
    if Squarefree m ∧ 1 < t then
      ∑ d ∈ r.divisors, (moebius d : ℝ) *
        min (2 * Real.log p) (max (Real.log p + Real.log q - |Real.log r - 2 * Real.log d|) 0)
    else 0
  let T (N : ℕ) (a b c : ℕ → ℝ) : ℝ :=
    ∑ n ∈ Ico 1 N with n % 2 = 1, (1/(n:ℝ) - 1/N) * (a n * (b (n+2) + b (n+4)) * c (n+6))
  ∃ C : ℝ, ∀ N : ℕ, T N E E E ≤ 25/4 * Real.log N + C

/-- One prime and two composite weights, summed over the three placements. -/
def H2 : Prop :=
  let E (m : ℕ) : ℝ :=
    let p := m.minFac
    let t := m / p
    let q := t.minFac
    let r := t / q
    if Squarefree m ∧ 1 < t then
      ∑ d ∈ r.divisors, (moebius d : ℝ) *
        min (2 * Real.log p) (max (Real.log p + Real.log q - |Real.log r - 2 * Real.log d|) 0)
    else 0
  let P (m : ℕ) : ℝ := if m.Prime then Real.log m else 0
  let T (N : ℕ) (a b c : ℕ → ℝ) : ℝ :=
    ∑ n ∈ Ico 1 N with n % 2 = 1, (1/(n:ℝ) - 1/N) * (a n * (b (n+2) + b (n+4)) * c (n+6))
  ∃ C : ℝ, ∀ N : ℕ, 33/2 * Real.log N ≤
    T N P E E + T N E P E + T N E E P + C

/-- Two primes and one composite weight. Only a cofinal set of cutoffs is needed. -/
def H3 : Prop :=
  let E (m : ℕ) : ℝ :=
    let p := m.minFac
    let t := m / p
    let q := t.minFac
    let r := t / q
    if Squarefree m ∧ 1 < t then
      ∑ d ∈ r.divisors, (moebius d : ℝ) *
        min (2 * Real.log p) (max (Real.log p + Real.log q - |Real.log r - 2 * Real.log d|) 0)
    else 0
  let P (m : ℕ) : ℝ := if m.Prime then Real.log m else 0
  let T (N : ℕ) (a b c : ℕ → ℝ) : ℝ :=
    ∑ n ∈ Ico 1 N with n % 2 = 1, (1/(n:ℝ) - 1/N) * (a n * (b (n+2) + b (n+4)) * c (n+6))
  ∀ M : ℕ, ∃ N ≥ M,
    T N E P P + T N P E P + T N P P E ≤ 71/4 * Real.log N

lemma onOddFactors {m : ℕ} (hm : 2 ≤ m) (hμ : moebius m = -1) :
    (fun m : ℕ => if Squarefree m then
      ∑ d ∈ m.divisors, (moebius (m / d) : ℝ) * max (Real.log m - 2 * Real.log d) 0
    else 0) m =
        if m.Prime then -Real.log m else 0 := by
  have hp := prime_detector hm
  have hv := opposite_factor m
  dsimp only at hp hv ⊢
  rw [hv]
  rw [hμ, Int.cast_neg, Int.cast_one] at hp ⊢
  split_ifs at hp ⊢ <;> linarith

lemma vanishesFour (m : ℕ) (h : 4 ∣ m) :
    (fun m : ℕ => if Squarefree m then
      ∑ d ∈ m.divisors, (moebius (m / d) : ℝ) * max (Real.log m - 2 * Real.log d) 0
    else 0) m = 0 := by
  have hn : ¬ Squarefree m := by
    intro hs
    have hu := hs 2 h
    norm_num at hu
  exact if_neg hn

lemma evenGone (n d : ℕ) (hn : n % 2 = 0) :
    let V := (fun m : ℕ => if Squarefree m then
      ∑ d ∈ m.divisors, (moebius (m / d) : ℝ) * max (Real.log m - 2 * Real.log d) 0
    else 0)
    V n * V (n+d) * V (n+6) = 0 := by
  intro V
  have hd : 4 ∣ n ∨ 4 ∣ n+6 := by omega
  rcases hd with h|h
  · have e : V n = 0 := vanishesFour _ h
    rw [e, zero_mul, zero_mul]
  · have e : V (n+6) = 0 := vanishesFour _ h
    rw [e, mul_zero]

/-- Sum first over the two choices of whether a divisor contains p. -/
lemma peel_prime {p r : ℕ} (hp : p.Prime) (hs : Squarefree (p*r)) (g : ℕ → ℝ) :
    (∑ d ∈ (p*r).divisors, (moebius d : ℝ) * g d) =
      ∑ d ∈ r.divisors, (moebius d : ℝ) * (g d - g (p*d)) := by
  have hpr := Nat.coprime_of_squarefree_mul hs
  rw [hpr.divisors_mul, sum_map]
  let h (x : ℕ × ℕ) := (moebius (x.1*x.2) : ℝ) * g (x.1*x.2)
  change ∑ x ∈ (p.divisors ×ˢ r.divisors).attach, h x.val = _
  rw [sum_attach, sum_product, hp.divisors, sum_pair hp.ne_one.symm, ← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have hpd := Nat.Coprime.of_dvd_right (Nat.dvd_of_mem_divisors hd) hpr
  dsimp only [h]
  rw [one_mul, isMultiplicative_moebius.map_mul_of_coprime hpd, moebius_apply_prime hp]
  push_cast
  ring

/-- Two differences of the positive part form a trapezoid. -/
lemma trapezoid (a b z : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    (max z 0 - max (z - 2*a) 0) -
      (max (z - 2*b) 0 - max (z - 2*a - 2*b) 0) =
    min (2*a) (max (a+b - |z - (a+b)|) 0) := by
  rcases le_total z (a+b) with h | h
  · rw [abs_of_nonpos (by linarith : z - (a+b) ≤ 0),
      max_eq_right (by linarith : z - 2*b ≤ 0),
      max_eq_right (by linarith : z - 2*a - 2*b ≤ 0),
      show a+b - -(z - (a+b)) = z by ring]
    rcases le_total z (2*a) with h' | h'
    · rw [max_eq_right (by linarith : z - 2*a ≤ 0), min_eq_right (max_le h' (by linarith))]
      ring
    · rw [max_eq_left (by linarith : 0 ≤ z - 2*a), max_eq_left (by linarith : 0 ≤ z),
        min_eq_left h']
      ring
  · rw [abs_of_nonneg (by linarith : 0 ≤ z - (a+b)),
      max_eq_left (by linarith : 0 ≤ z), max_eq_left (by linarith : 0 ≤ z - 2*a)]
    rcases le_total z (2*b) with h' | h'
    · rw [max_eq_right (by linarith : z - 2*b ≤ 0),
        max_eq_right (by linarith : z - 2*a - 2*b ≤ 0),
        min_eq_left (le_max_of_le_left (by linarith))]
      ring
    · rw [max_eq_left (by linarith : 0 ≤ z - 2*b),
        min_eq_right (max_le (by linarith) (by linarith))]
      rcases le_total z (2*a+2*b) with h'' | h''
      · rw [max_eq_right (by linarith : z - 2*a - 2*b ≤ 0),
          max_eq_left (by linarith : 0 ≤ a+b - (z - (a+b)))]
        ring
      · rw [max_eq_left (by linarith : 0 ≤ z - 2*a - 2*b),
          max_eq_right (by linarith : a+b - (z - (a+b)) ≤ 0)]
        ring

lemma peel_two {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q)
    (hs : Squarefree (p * (q*r))) :
    (∑ d ∈ (p * (q*r)).divisors, (moebius d : ℝ) *
      max (Real.log (p * (q*r) : ℕ) - 2 * Real.log d) 0) =
      (fun (p q r : ℕ) =>
    ∑ d ∈ r.divisors, (moebius d : ℝ) *
      min (2 * Real.log p) (max (Real.log p + Real.log q - |Real.log r - 2 * Real.log d|) 0)) p q r := by
  have hs' := hs.squarefree_of_dvd (dvd_mul_left (q*r) p)
  have hr : 0 < r := Nat.pos_of_ne_zero (right_ne_zero_of_mul hs'.ne_zero)
  have hp0 := hp.pos
  have hq0 := hq.pos
  have hl : Real.log p ≤ Real.log q :=
    Real.log_le_log (by positivity) (by exact_mod_cast hpq)
  let g (d : ℕ) := max (Real.log (p * (q*r) : ℕ) - 2 * Real.log d) 0
  rw [peel_prime hp hs g, peel_prime hq hs' (fun d => g d - g (p*d))]
  refine sum_congr rfl fun d hd => ?_
  have hd0 := Nat.pos_of_mem_divisors hd
  have ht := trapezoid (Real.log p) (Real.log q)
    (Real.log (p * (q*r) : ℕ) - 2 * Real.log d) (Real.log_natCast_nonneg p) hl
  dsimp only [g]
  simp only [Nat.cast_mul, Real.log_mul (by positivity : (p:ℝ) ≠ 0) (by positivity : (q:ℝ) * r ≠ 0),
    Real.log_mul (by positivity : (q:ℝ) ≠ 0) (by positivity : (r:ℝ) ≠ 0),
    Real.log_mul (by positivity : (p:ℝ) ≠ 0) (by positivity : (d:ℝ) ≠ 0),
    Real.log_mul (by positivity : (q:ℝ) ≠ 0) (by positivity : (d:ℝ) ≠ 0),
    Real.log_mul (by positivity : (p:ℝ) ≠ 0) (by positivity : (q:ℝ) * d ≠ 0)] at ht ⊢
  apply congrArg ((moebius d : ℝ) * ·)
  convert ht using 1 <;> ring_nf

lemma composite_kernel {m : ℕ} (hm : 1 ≤ m) (hn : ¬m.Prime) :
    (fun (m : ℕ) =>
    let p := m.minFac
    let t := m / p
    let q := t.minFac
    let r := t / q
    if Squarefree m ∧ 1 < t then
      ∑ d ∈ r.divisors, (moebius d : ℝ) *
        min (2 * Real.log p) (max (Real.log p + Real.log q - |Real.log r - 2 * Real.log d|) 0)
    else 0) m =
    if Squarefree m then
      ∑ d ∈ m.divisors, (moebius d : ℝ) * max (Real.log m - 2 * Real.log d) 0
    else 0 := by
  by_cases h1 : m = 1
  · subst m
    simp
  by_cases hs : Squarefree m
  · let p := m.minFac
    let t := m / p
    let q := t.minFac
    let r := t / q
    have hp : p.Prime := Nat.minFac_prime h1
    have ht : 1 < t := hp.one_lt.trans_le (Nat.minFac_le_div hm hn)
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hpt : p*t = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
    have hqr : q*r = t := Nat.mul_div_cancel' (Nat.minFac_dvd t)
    have hqm : q ∣ m := dvd_trans (Nat.minFac_dvd t)
      (Nat.div_dvd_of_dvd (Nat.minFac_dvd m))
    have hpq : p ≤ q := Nat.minFac_le_of_dvd hq.two_le hqm
    have he : p * (q*r) = m := by rw [hqr, hpt]
    have hsf : Squarefree (p * (q*r)) := by rw [he]; exact hs
    have h2 := peel_two hp hq hpq hsf
    rw [he] at h2
    dsimp only
    rw [if_pos hs, if_pos (show Squarefree m ∧ 1 < t from ⟨hs,ht⟩)]
    exact h2.symm
  · simp [hs]

lemma prime_kernel {m : ℕ} (hp : m.Prime) :
    (fun (m : ℕ) =>
    let p := m.minFac
    let t := m / p
    let q := t.minFac
    let r := t / q
    if Squarefree m ∧ 1 < t then
      ∑ d ∈ r.divisors, (moebius d : ℝ) *
        min (2 * Real.log p) (max (Real.log p + Real.log q - |Real.log r - 2 * Real.log d|) 0)
    else 0) m = 0 := by
  simp [hp.minFac_eq, Nat.div_self hp.pos]

lemma complementary_kernel {m : ℕ} (hm : 1 ≤ m) :
    (fun m : ℕ => if Squarefree m then
      ∑ d ∈ m.divisors, (moebius (m / d) : ℝ) * max (Real.log m - 2 * Real.log d) 0
    else 0) m = (fun (m : ℕ) =>
    let p := m.minFac
    let t := m / p
    let q := t.minFac
    let r := t / q
    if Squarefree m ∧ 1 < t then
      ∑ d ∈ r.divisors, (moebius d : ℝ) *
        min (2 * Real.log p) (max (Real.log p + Real.log q - |Real.log r - 2 * Real.log d|) 0)
    else 0) m - (fun m : ℕ => if m.Prime then Real.log m else 0) m := by
  by_cases hp : m.Prime
  · have hv := onOddFactors hp.two_le (moebius_apply_prime hp)
    rw [hv, prime_kernel hp]
    simp [hp]
  rw [composite_kernel hm hp]
  by_cases h1 : m = 1
  · subst m
    simp
  have hd := prime_detector (by omega : 2 ≤ m)
  have hv := opposite_factor m
  dsimp only at hd hv ⊢
  rw [hv, if_neg hp]
  rw [if_neg hp, mul_sub, mul_one] at hd
  rw [mul_comm]
  linarith only [hd]

/-- A squarefree divisor is selected by a subset of the prime factors. -/
lemma sf_card {m : ℕ} (hs : Squarefree m) : m.divisors.card = 2 ^ m.primeFactors.card := by
  have h := Nat.sum_divisors_filter_squarefree hs.ne_zero (f := fun _ => (1 : ℕ))
  rw [Nat.divisors_filter_squarefree_of_squarefree hs, Nat.factors_eq] at h
  simpa using h

lemma factors_bound (K m : ℕ) (hk : 0 < K) (hs : Squarefree m) :
    K ^ m.primeFactors.card ≤ K ^ K * m := by
  have hc : (m.primeFactors.filter (· < K)).card ≤ K := by
    simpa using card_le_card (show m.primeFactors.filter (· < K) ⊆ range K from
      fun _ h => mem_range.mpr (mem_filter.mp h).2)
  have hbig : (∏ x ∈ m.primeFactors with ¬ x < K, K) ≤
      ∏ p ∈ m.primeFactors with ¬ p < K, p := by
    apply prod_le_prod' (fun p hp => le_of_not_gt (mem_filter.mp hp).2)
  have hsub : (∏ p ∈ m.primeFactors with ¬ p < K, p) ≤ ∏ p ∈ m.primeFactors, p :=
    prod_le_prod_of_subset_of_one_le' (filter_subset _ _) (fun _ hp _ =>
      (Nat.prime_of_mem_primeFactors hp).one_le)
  rw [Nat.prod_primeFactors_of_squarefree hs] at hsub
  rw [← prod_const, ← prod_filter_mul_prod_filter_not m.primeFactors (· < K)]
  apply Nat.mul_le_mul _ (hbig.trans hsub)
  rw [prod_const]
  exact Nat.pow_le_pow_right hk hc

/-- We only need the implied constant to be finite. -/
lemma divisor_bound : ∃ B : ℝ, 1 ≤ B ∧ ∀ m : ℕ, Squarefree m →
    (max (m.divisors.card : ℝ) (Real.log m)) ^ 12 ≤ B * m := by
  let K : ℕ := 2^12
  refine ⟨max (1 : ℝ) (max (↑(K^K) : ℝ) (↑(Nat.factorial 12) : ℝ)), le_max_left _ _, ?_⟩
  intro m hs
  have hm : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs.ne_zero
  rcases le_total (Real.log m) (m.divisors.card : ℝ) with h | h
  · rw [max_eq_left h, sf_card hs]
    have hd : (2 ^ m.primeFactors.card)^12 ≤ K^K*m := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      exact factors_bound K m (by unfold K; positivity) hs
    exact le_trans (by exact_mod_cast hd : ((↑(2 ^ m.primeFactors.card : ℕ) : ℝ))^12 ≤
      (↑(K^K) : ℝ)*m) (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) hm.le)
  · rw [max_eq_right h]
    have hlog := Real.pow_div_factorial_le_exp _ (Real.log_natCast_nonneg m) 12
    rw [Real.exp_log hm, div_le_iff₀ (by positivity), mul_comm] at hlog
    exact hlog.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) hm.le)

lemma complement_sixth :
    let V := (fun m : ℕ => if Squarefree m then
      ∑ d ∈ m.divisors, (moebius (m / d) : ℝ) * max (Real.log m - 2 * Real.log d) 0
    else 0)
    ∃ B : ℝ, 1 ≤ B ∧ ∀ m : ℕ, |V m| ^ 6 ≤ B * m := by
  intro V
  obtain ⟨B, hB, hb⟩ := divisor_bound
  refine ⟨B, hB, fun m => ?_⟩
  have hB' : 0 ≤ B := by linarith
  by_cases hs : Squarefree m
  · have hv : |V m| ≤ m.divisors.card * Real.log m := by
      dsimp only [V]
      rw [if_pos hs]
      apply (abs_sum_le_sum_abs _ _).trans
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun d _ => ?_
      rw [abs_mul, abs_of_nonneg (le_max_right _ (0:ℝ))]
      have hmu : |(moebius (m / d) : ℝ)| ≤ 1 := by
        rw [← Int.cast_abs]
        exact_mod_cast (abs_moebius_le_one (n := m / d))
      exact (mul_le_of_le_one_left (le_max_right _ (0:ℝ)) hmu).trans
        (max_le (sub_le_self _ (mul_nonneg (by norm_num) (Real.log_natCast_nonneg d)))
          (Real.log_natCast_nonneg m))
    let a := max (m.divisors.card : ℝ) (Real.log m)
    have hv' : |V m| ≤ a^2 := by
      rw [sq]
      exact hv.trans (mul_le_mul (le_max_left _ _) (le_max_right _ _)
        (Real.log_natCast_nonneg m) ((Nat.cast_nonneg _).trans (le_max_left _ _)))
    exact (pow_le_pow_left₀ (abs_nonneg _) hv' 6).trans (by
      rw [← pow_mul]
      exact hb m hs)
  · simp only [V, if_neg hs, abs_zero, zero_pow (by decide : 6 ≠ 0)]
    positivity

lemma triple_le {u v w B X : ℝ} (hB : 1 ≤ B) (hX : 0 ≤ X)
    (hu : |u|^6 ≤ B * (9*X^2)) (hv : |v|^6 ≤ B * (9*X^2))
    (hw : |w|^6 ≤ B * (9*X^2)) : |u*v*w| ≤ 3*B*X := by
  have hb : 0 ≤ B := by linarith
  let a := max |u| (max |v| |w|)
  have ha : 0 ≤ a := (abs_nonneg _).trans (le_max_left _ _)
  have h6 : a^6 ≤ B * (9*X^2) := by
    dsimp only [a]
    rcases le_total |v| |w| with h | h
    · rw [max_eq_right h]
      rcases le_total |u| |w| with h' | h'
      · rwa [max_eq_right h']
      · rwa [max_eq_left h']
    · rw [max_eq_left h]
      rcases le_total |u| |v| with h' | h'
      · rwa [max_eq_right h']
      · rwa [max_eq_left h']
  have hu' : |u| ≤ a := le_max_left _ _
  have hv' : |v| ≤ a := (le_max_left _ _).trans (le_max_right _ _)
  have hw' : |w| ≤ a := (le_max_right _ _).trans (le_max_right _ _)
  calc
    _ = |u| * |v| * |w| := by rw [abs_mul, abs_mul]
    _ ≤ a*a*a := by gcongr
    _ ≤ 3*B*X := by
      apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
      rw [show (a*a*a)^2 = a^6 by ring]
      have hbb : B ≤ B^2 := by nlinarith only [hB]
      have hh := mul_le_mul_of_nonneg_right hbb (sq_nonneg X)
      linarith only [hh, h6]

/-- The 1/n-weighted mass between one square and any point before the next
is bounded independently of the square. -/
lemma between_squares (V : ℕ → ℝ) {B : ℝ} (hB : 1 ≤ B)
    (hb : ∀ m : ℕ, |V m|^6 ≤ B * m) {X N : ℕ} (hx : 1 ≤ X)
    (h1 : X^2 ≤ N) (h2 : N < (X+1)^2) :
    -(12*B) ≤ ∑ n ∈ Ico (X^2) N, (fun (V : ℕ → ℝ) (n : ℕ) =>
      V n * V (n+2) * V (n+6) + V n * V (n+4) * V (n+6)) V n / n := by
  have hb0 : 0 ≤ B := by linarith
  have hx0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hcard : (↑(N-X^2 : ℕ) : ℝ) ≤ 2*X := by
    exact_mod_cast (show N-X^2 ≤ 2*X by
      have : N ≤ X^2+2*X := by nlinarith
      omega)
  calc
    -(12*B) = (2*X : ℝ) * (-(6*B) / X) := by field_simp; ring
    _ ≤ ∑ _n ∈ Ico (X^2) N, -(6*B) / (X:ℝ) := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Ico]
      exact mul_le_mul_of_nonpos_right hcard
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hx0.le)
    _ ≤ _ := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hlo,hhi⟩ := mem_Ico.mp hn
      have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by nlinarith)
      have hlow : (X:ℝ)^2 ≤ n := by exact_mod_cast hlo
      have part (j : ℕ) (hj : j ≤ 6) : |V (n+j)|^6 ≤ B * (9 * (X:ℝ)^2) := by
        apply (hb _).trans
        apply mul_le_mul_of_nonneg_left _ hb0
        exact_mod_cast (show n+j ≤ 9*X^2 by nlinarith)
      have ha := part 0 (by decide)
      rw [Nat.add_zero] at ha
      have ht (d : ℕ) (hd : d ≤ 6) := (abs_le.mp
        (triple_le hB hx0.le ha (part d hd) (part 6 le_rfl))).1
      dsimp only
      rw [div_le_div_iff₀ hx0 hn']
      have hv := add_le_add (ht 2 (by decide)) (ht 4 (by decide))
      linarith only [mul_le_mul_of_nonneg_right hv hx0.le,
        mul_le_mul_of_nonneg_left hlow hb0]

/-- If every sufficiently large window failed, *every* prefix would have a
logarithmic lower bound, up to a constant. Descend via the integer square root. -/
lemma prefix_floor (f : ℕ → ℝ) (K : ℝ)
    (hgap : ∀ X N : ℕ, 1 ≤ X → X^2 ≤ N → N < (X+1)^2 →
      -K ≤ ∑ n ∈ Ico (X^2) N, f n / n)
    (M : ℕ)
    (hbad : ∀ X ≥ M, 8 * Real.log X < ∑ n ∈ Ico X (X^2), f n / n) :
    ∃ D : ℝ, ∀ N : ℕ, 31/4 * Real.log N + D ≤ ∑ n ∈ Ico 1 N, f n / n := by
  let H (N : ℕ) := ∑ n ∈ Ico 1 N, f n / n
  let G (N : ℕ) := H N - 31/4 * Real.log N
  obtain ⟨L, hL⟩ := exists_nat_gt (Real.exp (4*K + 31*Real.log 4))
  let R := (L+M+2)^2
  obtain ⟨a,_,ha⟩ := exists_min_image (range R) G
    ⟨0, mem_range.mpr (by dsimp only [R]; positivity)⟩
  refine ⟨G a, fun N => ?_⟩
  suffices G a ≤ G N by
    dsimp only [G, H] at this ⊢
    linarith
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hN : N < R
    · exact ha N (mem_range.mpr hN)
    let X := N.sqrt
    have hx : L+M+2 ≤ X := Nat.le_sqrt'.mpr (le_of_not_gt hN)
    have hx1 : 1 ≤ X := by omega
    have hsq : X^2 ≤ N := Nat.le_sqrt'.mp (le_refl X)
    have hnext : N < (X+1)^2 := by simpa only [pow_two] using Nat.lt_succ_sqrt N
    have hxN : X < N := Nat.sqrt_lt_self (show 1 < N by nlinarith)
    have hxpos : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
    have hnpos : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hlogx : 4*K + 31*Real.log 4 < Real.log X :=
      (Real.lt_log_iff_exp_lt hxpos).mpr (hL.trans_le (by exact_mod_cast (show L ≤ X by omega)))
    have hlogn : Real.log N ≤ Real.log 4 + 2 * Real.log X := by
      have h := Real.log_le_log hnpos (show (N:ℝ) ≤ 4*(X:ℝ)^2 by
        exact_mod_cast (show N ≤ 4*X^2 by nlinarith))
      rwa [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat] at h
    have hwin := hbad X (by omega)
    have hrest := hgap X N hx1 hsq hnext
    have hsum := sum_Ico_consecutive (fun n : ℕ => f n / n) hx1 (show X ≤ X^2 by nlinarith)
    have hsum' := sum_Ico_consecutive (fun n : ℕ => f n / n) (show 1 ≤ X^2 by nlinarith) hsq
    apply (ih X hxN).trans
    dsimp only [G, H]
    linarith only [hlogx,hlogn,hwin,hrest,hsum,hsum']

lemma log_average (N : ℕ) :
    (N:ℝ) * (Real.log N - 1) ≤ ∑ k ∈ Ico 1 (N+1), Real.log k := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [sum_Ico_succ_top (by omega : 1 ≤ k+1)]
    by_cases hk : k = 0
    · norm_num [hk]
    have hk' : 0 < (k:ℝ) := by positivity
    have h := Real.log_le_sub_one_of_pos (show 0 < ((k:ℝ)+1)/k by positivity)
    rw [Real.log_div (by positivity) hk'.ne',
      show ((k:ℝ)+1)/k-1 = 1/k by field_simp; ring] at h
    rw [le_div_iff₀ hk'] at h
    rw [Nat.cast_succ]
    linarith only [ih,h]

lemma smooth_sum (f : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Ico 1 (N+1), ∑ n ∈ Ico 1 k, f n / n =
      (N:ℝ) * (∑ n ∈ Ico 1 N, f n / n) - ∑ n ∈ Ico 1 N, f n := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [sum_Ico_succ_top (by omega : 1 ≤ k+1), ih]
    by_cases hk : k = 0
    · simp [hk]
    have hk' : 1 ≤ k := by omega
    rw [sum_Ico_succ_top hk', sum_Ico_succ_top hk', Nat.cast_succ]
    field_simp
    ring

lemma smooth_lower (f : ℕ → ℝ) (D : ℝ)
    (h : ∀ k : ℕ, 31/4 * Real.log k + D ≤ ∑ n ∈ Ico 1 k, f n / n)
    (N : ℕ) (hN : 1 ≤ N) :
    31/4 * (Real.log N - 1) + D ≤
      ∑ n ∈ Ico 1 N, (1/(n:ℝ) - 1/N) * f n := by
  have hsum := sum_le_sum (s := Ico 1 (N+1)) (fun k _ => h k)
  rw [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Ico, Nat.add_sub_cancel,
    nsmul_eq_mul, smooth_sum] at hsum
  have hN' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hrewrite (n : ℕ) : (1/(n:ℝ) - 1/N) * f n = f n / n - f n / N := by ring
  simp only [hrewrite, sum_sub_distrib, ← sum_div]
  apply (mul_le_mul_iff_right₀ hN').mp
  rw [mul_sub (N:ℝ), mul_div_cancel₀ _ hN'.ne']
  linarith only [hsum, log_average N]

lemma window_from_smooth (f : ℕ → ℝ) (K C : ℝ)
    (hgap : ∀ X N : ℕ, 1 ≤ X → X^2 ≤ N → N < (X+1)^2 →
      -K ≤ ∑ n ∈ Ico (X^2) N, f n / n)
    (h : ∀ M : ℕ, ∃ N ≥ M,
      (∑ n ∈ Ico 1 N, (1/(n:ℝ) - 1/N) * f n) ≤ 15/2 * Real.log N + C)
    (M : ℕ) : ∃ X ≥ M, (∑ n ∈ Ico X (X^2), f n / n) ≤ 8 * Real.log X := by
  by_contra! hbad
  obtain ⟨D,hd⟩ := prefix_floor f K hgap M hbad
  obtain ⟨L,hL⟩ := exists_nat_gt (Real.exp (4 * (C-D) + 31))
  obtain ⟨N,hN,hs⟩ := h (L+1)
  have hN' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog : 4 * (C-D) + 31 < Real.log N :=
    (Real.lt_log_iff_exp_lt hN').mpr (hL.trans_le (by exact_mod_cast (show L ≤ N by omega)))
  linarith only [hlog,hs,smooth_lower f D hd N (by omega)]

/-- The all-prime product has a favorable sign and can be discarded. -/
lemma combine_smooth (V E P : ℕ → ℝ)
    (h : ∀ m : ℕ, 1 ≤ m → V m = E m - P m)
    (hP : ∀ m, 0 ≤ P m)
    (he : ∀ n d : ℕ, n % 2 = 0 → V n * V (n+d) * V (n+6) = 0)
    (N : ℕ) :
    let T := (fun (N : ℕ) (a b c : ℕ → ℝ) =>
    ∑ n ∈ Ico 1 N with n % 2 = 1, (1/(n:ℝ) - 1/N) * (a n * (b (n+2) + b (n+4)) * c (n+6)))
    let f := (fun (V : ℕ → ℝ) (n : ℕ) =>
      V n * V (n+2) * V (n+6) + V n * V (n+4) * V (n+6)) V
    ∑ n ∈ Ico 1 N, (1/(n:ℝ) - 1/N) * f n ≤
      T N E E E - (T N P E E + T N E P E + T N E E P) +
        (T N E P P + T N P E P + T N P P E) := by
  intro T f
  dsimp only [T, f]
  simp only [← sum_add_distrib, ← sum_sub_distrib, sum_filter]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨hn1,hnN⟩ := mem_Ico.mp hn
  by_cases hh : n % 2 = 1
  · simp only [if_pos hh]
    rw [h n hn1, h (n+2) (by omega), h (n+4) (by omega), h (n+6) (by omega)]
    have hw : 0 ≤ 1/(n:ℝ) - 1/N :=
      sub_nonneg.mpr (one_div_le_one_div_of_le
        (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast hnN.le))
    have hpp := mul_nonneg hw (mul_nonneg
      (mul_nonneg (hP n) (add_nonneg (hP (n+2)) (hP (n+4)))) (hP (n+6)))
    linarith only [hpp]
  · have he' : n % 2 = 0 := by omega
    simp [hh, he n 2 he', he n 4 he']

theorem main : H1 → H2 → H3 → OMA.R_PrimeTriplets_prime_triplets_R3_H4_R1.H1 := by
  intro h₁ h₂ h₃
  let V := (fun m : ℕ => if Squarefree m then
      ∑ d ∈ m.divisors, (moebius (m / d) : ℝ) * max (Real.log m - 2 * Real.log d) 0
    else 0)
  let E := (fun (m : ℕ) =>
    let p := m.minFac
    let t := m / p
    let q := t.minFac
    let r := t / q
    if Squarefree m ∧ 1 < t then
      ∑ d ∈ r.divisors, (moebius d : ℝ) *
        min (2 * Real.log p) (max (Real.log p + Real.log q - |Real.log r - 2 * Real.log d|) 0)
    else 0)
  let P := (fun m : ℕ => if m.Prime then Real.log m else 0)
  let T := (fun (N : ℕ) (a b c : ℕ → ℝ) =>
    ∑ n ∈ Ico 1 N with n % 2 = 1, (1/(n:ℝ) - 1/N) * (a n * (b (n+2) + b (n+4)) * c (n+6)))
  let f := (fun (V : ℕ → ℝ) (n : ℕ) =>
      V n * V (n+2) * V (n+6) + V n * V (n+4) * V (n+6)) V
  obtain ⟨C₁,h₁⟩ := h₁
  obtain ⟨C₂,h₂⟩ := h₂
  have hP (m : ℕ) : 0 ≤ P m := by
    dsimp only [P]
    split
    · exact Real.log_natCast_nonneg m
    · exact le_rfl
  have hh (M : ℕ) : ∃ N ≥ M,
      (∑ n ∈ Ico 1 N, (1/(n:ℝ) - 1/N) * f n) ≤ 15/2 * Real.log N + (C₁+C₂) := by
    obtain ⟨N,hN,h₃⟩ := h₃ M
    refine ⟨N,hN,?_⟩
    have he (m : ℕ) (hm : 1 ≤ m) : V m = E m - P m := complementary_kernel hm
    apply (combine_smooth V E P he hP evenGone N).trans
    have ha : T N E E E ≤ 25/4 * Real.log N + C₁ := h₁ N
    have hb : 33/2 * Real.log N ≤ T N P E E + T N E P E + T N E E P + C₂ := h₂ N
    change T N E P P + T N P E P + T N P P E ≤ 71/4 * Real.log N at h₃
    change T N E E E - (T N P E E + T N E P E + T N E E P) +
      (T N E P P + T N P E P + T N P P E) ≤ _
    linarith only [ha,hb,h₃]
  obtain ⟨B,hB,hb⟩ := complement_sixth
  have hgap (X N : ℕ) (hx : 1 ≤ X) (h1 : X^2 ≤ N) (h2 : N < (X+1)^2) :
      -(12*B) ≤ ∑ n ∈ Ico (X^2) N, f n / n :=
    between_squares V hB hb hx h1 h2
  intro M _
  obtain ⟨X,hX,hwin⟩ := window_from_smooth f (12*B) (C₁+C₂) hgap hh M
  refine ⟨X,hX,?_⟩
  change (∑ i ∈ (Ico X (X^2)) ×ˢ ({2,4} : Finset ℕ),
      V i.1 * V (i.1+i.2) * V (i.1+6) / i.1) ≤ _
  rw [sum_product]
  simp only [sum_pair (by decide : (2:ℕ) ≠ 4), ← add_div]
  exact hwin

end OMA.R_PrimeTriplets_prime_triplets_R3_H4_R1_H1_R1
