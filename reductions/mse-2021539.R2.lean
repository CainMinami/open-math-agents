import OMAStatements.S_mse_2021539

-- Credit: @kumagi

/-!
# A central binomial test for missing consecutive-prime sums

For arbitrary positive A, strip from C = choose (2n) n its common
factor with (n!)² A. The quotient is exactly the squarefree product
of the primes in (n,2n] not dividing A. This is H1, proved below.

Take A to be a product of block sums in this window. We only need
lengths k ≤ √(2n), and zero-based starts a ≤ (⌊2n/k⌋ - k)/2.
No primality or distinctness test on the sums is needed. Thus one
gcd measures the exceptions in the whole window, with multiplicities
removed. The bounds below also apply if there are many exceptions.

H2 (open) asks for a lower bound on that gcd only at powers of two.
The reverse implication is included so failure would give a disproof.
Two weaker necessary conditions give routes to a negative answer.
For R = C/gcd(C,(n!)²), put G = gcd(R,A). Finiteness would imply
* log₂(G)/n is eventually above every fixed rational below 2/3
  along powers of four (growth), and
* it exceeds every fixed rational below 1 arbitrarily far out
  along powers of two (frequent_growth).
Both proofs use elementary binomial bounds, without the PNT.
This concerns maximality in MSE 2021539, not its density question.
-/

namespace OMA.R_mse_2021539_R2

open Finset OMA.S_mse_2021539

def H1 : Prop := ∀ n A : ℕ, 0 < n → 0 < A →
  n.centralBinom / Nat.gcd n.centralBinom (n.factorial ^ 2 * A) =
    ∏ p ∈ (Ioc n (2*n)).filter (fun p => p.Prime ∧ ¬ p ∣ A), p

def H2 : Prop := ∃ J : ℕ, ∀ j ≥ J,
  let n := 2 ^ j
  let B := fun (a k : ℕ) => ∑ i ∈ range k, Nat.nth Nat.Prime (a+i)
  let A := ∏ k ∈ Icc 2 (Nat.sqrt (2*n)), ∏ a ∈ Iic ((2*n/k-k)/2),
    if n < B a k ∧ B a k ≤ 2*n then B a k else 1
  n.centralBinom < (n+1) * Nat.gcd n.centralBinom (n.factorial ^ 2 * A)

lemma small_factor {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hs : p ≤ n) :
    n.centralBinom.factorization p ≤ (n.factorial ^ 2).factorization p := by
  apply (hp.pow_dvd_iff_le_factorization (by positivity)).mp
  have h : p ^ n.centralBinom.factorization p ≤ 2*n :=
    Nat.pow_factorization_choose_le (by omega : 0 < 2*n)
  generalize n.centralBinom.factorization p = k at *
  cases k with
  | zero => simp
  | succ k =>
    rw [pow_succ] at h ⊢
    have hle : p ^ k ≤ n := by nlinarith [hp.two_le]
    rw [sq]
    exact Nat.mul_dvd_mul (Nat.dvd_factorial (pow_pos hp.pos k) hle)
      (Nat.dvd_factorial hp.pos hs)

lemma window_factor {n p : ℕ} (hp : p.Prime) (h : n < p) (h' : p ≤ 2*n) :
    n.centralBinom.factorization p = 1 := by
  have ha : p ∣ (2*n).factorial := Nat.dvd_factorial hp.pos h'
  rw [← Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2*n),
    show 2*n-n=n by omega, hp.dvd_mul, hp.dvd_mul, hp.dvd_factorial] at ha
  have hd : p ∣ n.centralBinom := (ha.resolve_right (by omega)).resolve_right (by omega)
  apply le_antisymm
  · exact Nat.factorization_choose_le_one (by nlinarith [hp.two_le] : 2*n < p^2)
  · exact (hp.dvd_iff_one_le_factorization (Nat.centralBinom_pos n).ne').mp hd

lemma residual {n A p : ℕ} (hn : 0 < n) (ha : 0 < A) (hp : p.Prime) :
    (n.centralBinom / Nat.gcd n.centralBinom (n.factorial ^ 2 * A)).factorization p =
      if n < p ∧ p ≤ 2*n ∧ ¬ p ∣ A then 1 else 0 := by
  have hc := Nat.centralBinom_pos n
  have hf := Nat.factorial_pos n
  rw [Nat.factorization_div (Nat.gcd_dvd_left ..),
    Nat.factorization_gcd hc.ne' (by positivity),
    Nat.factorization_mul (by positivity) ha.ne', Finsupp.tsub_apply,
    Finsupp.inf_apply, Finsupp.add_apply]
  change _ - min _ _ = _
  by_cases hs : p ≤ n
  · rw [if_neg (by omega)]
    have := small_factor hn hp hs
    omega
  by_cases hb : p ≤ 2*n
  · have hh : ¬p ∣ n.factorial ^ 2 :=
      fun hd => hs (hp.dvd_factorial.mp (hp.dvd_of_dvd_pow hd))
    rw [window_factor hp (by omega) hb, Nat.factorization_eq_zero_of_not_dvd hh]
    by_cases hd : p ∣ A
    · have := (hp.dvd_iff_one_le_factorization ha.ne').mp hd
      rw [if_neg (by simp [hd])]
      omega
    · rw [if_pos ⟨by omega, hb, hd⟩, Nat.factorization_eq_zero_of_not_dvd hd]
      decide
  · rw [if_neg (by omega), Nat.factorization_centralBinom_eq_zero_of_two_mul_lt (by omega)]
    simp

theorem strip : H1 := by
  intro n A hn ha
  let S := (Ioc n (2*n)).filter (fun p => p.Prime ∧ ¬ p ∣ A)
  have prime : ∀ p ∈ S, Nat.Prime p := fun p h => (mem_filter.mp h).2.1
  have pos : ∀ p ∈ S, 0 < p := fun p h => (prime p h).pos
  have hc := Nat.centralBinom_pos n
  apply Nat.eq_of_factorization_eq
  · exact (Nat.div_pos (Nat.le_of_dvd hc (Nat.gcd_dvd_left ..))
      (Nat.gcd_pos_of_pos_left _ hc)).ne'
  · exact (prod_pos pos).ne'
  intro p
  by_cases hp : p.Prime
  · rw [residual hn ha hp, Nat.factorization_prod_apply (fun q h => (pos q h).ne')]
    change _ = ∑ q ∈ S, Nat.factorization q p
    have e : (∑ q ∈ S, Nat.factorization q p) = ∑ q ∈ S, if q = p then 1 else 0 := by
      refine sum_congr rfl fun q hq => ?_
      rw [(prime q hq).factorization, Finsupp.single_apply]
    rw [e]
    simp [S, hp, and_assoc]
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]

lemma nth_lower (i : ℕ) : 2*i+1 ≤ Nat.nth Nat.Prime i := by
  induction i with
  | zero => simp [Nat.nth_prime_zero_eq_two]
  | succ i ih =>
    have h : Nat.nth Nat.Prime i < Nat.nth Nat.Prime (i+1) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
    obtain ⟨u, hu⟩ := (Nat.prime_nth_prime (i+1)).odd_of_ne_two
      (by have := Nat.add_two_le_nth_prime (i+1); omega)
    omega

lemma block_lower (a k : ℕ) :
    k*(2*a+k) ≤ ∑ i ∈ range k, Nat.nth Nat.Prime (a+i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    nlinarith [nth_lower (a+k)]

lemma truncate {a k n : ℕ} (hk : 2 ≤ k)
    (hb : (∑ i ∈ range k, Nat.nth Nat.Prime (a+i)) ≤ 2*n) :
    k ≤ Nat.sqrt (2*n) ∧ a ≤ (2*n/k-k)/2 := by
  have h := (block_lower a k).trans hb
  rw [mul_comm] at h
  have h' := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr h
  exact ⟨Nat.le_sqrt.mpr (by nlinarith), by omega⟩

lemma blocks (n : ℕ) :
  let B := fun (a k : ℕ) => ∑ i ∈ range k, Nat.nth Nat.Prime (a+i)
  let A := ∏ k ∈ Icc 2 (Nat.sqrt (2*n)), ∏ a ∈ Iic ((2*n/k-k)/2),
    if n < B a k ∧ B a k ≤ 2*n then B a k else 1
  0 < A ∧ ∀ p : ℕ, p.Prime → n < p → p ≤ 2*n → (p ∣ A ↔ InS p) := by
  intro B A
  have hf : ∀ a k, 0 < (if n < B a k ∧ B a k ≤ 2*n then B a k else 1) := by
    intro a k
    split <;> omega
  refine ⟨prod_pos (fun k _ => prod_pos (fun a _ => hf a k)), ?_⟩
  intro p hp h1 h2
  simp only [A, hp.prime.dvd_finsetProd_iff, mem_Icc, mem_Iic]
  constructor
  · rintro ⟨k, ⟨hk, _⟩, a, _, hd⟩
    split at hd
    · rename_i hw
      have he := Nat.eq_of_dvd_of_lt_two_mul (by omega : B a k ≠ 0) hd (by omega)
      refine ⟨a+1, k-1, by omega, by omega, ?_⟩
      rw [Nat.add_sub_cancel, Nat.sub_add_cancel (by omega : 1 ≤ k)]
      exact he.symm
    · exact (hp.not_dvd_one hd).elim
  · rintro ⟨b, m, _, hm, he⟩
    change p = B (b-1) (m+1) at he
    have hb : B (b-1) (m+1) ≤ 2*n := he ▸ h2
    obtain ⟨hk, ha⟩ := truncate (a := b-1) (k := m+1) (n := n) (by omega) hb
    refine ⟨m+1, ⟨by omega, hk⟩, b-1, ha, ?_⟩
    rw [← he, if_pos ⟨h1, h2⟩]

open scoped Classical in
theorem missing_product (h : H1) {n : ℕ} (hn : 0 < n) :
  let B := fun (a k : ℕ) => ∑ i ∈ range k, Nat.nth Nat.Prime (a+i)
  let A := ∏ k ∈ Icc 2 (Nat.sqrt (2*n)), ∏ a ∈ Iic ((2*n/k-k)/2),
    if n < B a k ∧ B a k ≤ 2*n then B a k else 1
  let S := (Ioc n (2*n)).filter (fun p => p.Prime ∧ ¬ InS p)
  n.centralBinom / Nat.gcd n.centralBinom (n.factorial ^ 2 * A) = ∏ p ∈ S, p := by
  intro B A S
  obtain ⟨ha, hd⟩ := blocks n
  rw [h n A hn ha]
  refine prod_congr (filter_congr ?_) (fun _ _ => rfl)
  intro p hp
  obtain ⟨h1, h2⟩ := mem_Ioc.mp hp
  exact and_congr_right fun h' => not_congr (hd p h' h1 h2)

open scoped Classical in
theorem missing_count {n : ℕ} (hn : 0 < n) :
  let B := fun (a k : ℕ) => ∑ i ∈ range k, Nat.nth Nat.Prime (a+i)
  let A := ∏ k ∈ Icc 2 (Nat.sqrt (2*n)), ∏ a ∈ Iic ((2*n/k-k)/2),
    if n < B a k ∧ B a k ≤ 2*n then B a k else 1
  let S := (Ioc n (2*n)).filter (fun p => p.Prime ∧ ¬ InS p)
  let q := n.centralBinom / Nat.gcd n.centralBinom (n.factorial ^ 2 * A)
  (n+1)^S.card ≤ q ∧ q ≤ (2*n)^S.card := by
  intro B A S q
  have he : q = ∏ p ∈ S, p := missing_product strip hn
  rw [he, ← prod_const, ← prod_const]
  constructor
  · exact prod_le_prod' fun p hp => (mem_Ioc.mp (mem_filter.mp hp).1).1
  · exact prod_le_prod' fun p hp => (mem_Ioc.mp (mem_filter.mp hp).1).2

/-- Cost of replacing the high prime factors of a divisor of the
central binomial coefficient by a primorial. -/
lemma cut {n D m : ℕ} (hn : 0 < n) (hd : 0 < D)
    (hle : D.factorization ≤ n.centralBinom.factorization)
    (hs : ∀ p ∈ D.primeFactors, p ≤ m) :
    D ≤ (2*n)^Nat.sqrt (2*n) * primorial m := by
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hd.ne']
  rw [← prod_filter_mul_prod_filter_not D.primeFactors (· ≤ Nat.sqrt (2*n))]
  apply Nat.mul_le_mul
  · refine (prod_le_prod' (fun p hp => ?_ : ∀ p ∈ D.primeFactors.filter
        (· ≤ Nat.sqrt (2*n)), p ^ D.factorization p ≤ 2*n)).trans ?_
    · have hprime := (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1
      exact (Nat.pow_le_pow_right hprime.pos (hle p)).trans
        (Nat.pow_factorization_choose_le (by omega : 0 < 2*n))
    rw [prod_const]
    apply Nat.pow_le_pow_right (by omega)
    have hsub : D.primeFactors.filter (· ≤ Nat.sqrt (2*n)) ⊆ Icc 1 (Nat.sqrt (2*n)) :=
      fun p h => mem_Icc.mpr ⟨(Nat.mem_primeFactors.mp (mem_filter.mp h).1).1.pos,
        (mem_filter.mp h).2⟩
    simpa using card_le_card hsub
  · refine (prod_le_prod' fun p hp => (?_ : p^D.factorization p ≤ p)).trans ?_
    · obtain ⟨h1, h2⟩ := mem_filter.mp hp
      refine (Nat.pow_le_pow_right (Nat.mem_primeFactors.mp h1).1.pos
        ((hle p).trans ?_)).trans (pow_one p).le
      exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp h2))
    apply prod_le_prod_of_subset_of_one_le'
    · intro p hp
      have h := (mem_filter.mp hp).1
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hs p h)), (Nat.mem_primeFactors.mp h).1⟩
    · exact fun _ hp _ => (mem_filter.mp hp).2.pos

/-- The small-prime contribution. As in Mathlib's Bertrand argument,
split at √(2n), and exploit the missing strip from 2n/3 to n. -/
lemma smooth_bound {n : ℕ} (hn : 2 < n) :
    Nat.gcd n.centralBinom (n.factorial^2) ≤
      (2*n)^Nat.sqrt (2*n) * 4^(2*n/3) := by
  let D := Nat.gcd n.centralBinom (n.factorial^2)
  have hc := Nat.centralBinom_pos n
  have hd : 0 < D := Nat.gcd_pos_of_pos_left _ hc
  have hle : D.factorization ≤ n.centralBinom.factorization :=
    (Nat.factorization_le_iff_dvd hd.ne' hc.ne').mpr (Nat.gcd_dvd_left ..)
  have hs : ∀ p ∈ D.primeFactors, p ≤ 2*n/3 := by
    intro p hp
    obtain ⟨hp, hdiv, _⟩ := Nat.mem_primeFactors.mp hp
    have hsmall := hp.dvd_factorial.mp (hp.dvd_of_dvd_pow
      (dvd_trans hdiv (Nat.gcd_dvd_right ..)))
    have hpos := ((hp.dvd_iff_one_le_factorization hd.ne').mp hdiv).trans (hle p)
    by_contra! he
    rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hsmall (by omega)] at hpos
    omega
  exact (cut (by omega : 0 < n) hd hle hs).trans
    (Nat.mul_le_mul_left _ (primorial_le_four_pow _))

lemma saturated {n A : ℕ} (hn : 0 < n)
    (hall : ∀ p : ℕ, n < p → p ≤ 2*n → p.Prime → p ∣ A) :
    n.centralBinom / Nat.gcd n.centralBinom (n.factorial^2) ∣ A := by
  have he := strip n 1 hn (by decide)
  rw [mul_one] at he
  rw [he]
  refine prod_primes_dvd _ (fun p hp => (mem_filter.mp hp).2.1.prime) ?_
  intro p hp
  obtain ⟨hw, h, _⟩ := mem_filter.mp hp
  exact hall p (mem_Ioc.mp hw).1 (mem_Ioc.mp hw).2 h

lemma mass {n A : ℕ} (hn : 4 ≤ n)
    (hall : ∀ p : ℕ, n < p → p ≤ 2*n → p.Prime → p ∣ A) :
    let R := n.centralBinom / Nat.gcd n.centralBinom (n.factorial^2)
    4^n < n * ((2*n)^Nat.sqrt (2*n) * 4^(2*n/3)) * Nat.gcd R A := by
  intro R
  have hr : R ∣ A := saturated (by omega : 0 < n) hall
  rw [Nat.gcd_eq_left hr]
  have he : Nat.gcd n.centralBinom (n.factorial^2) * R = n.centralBinom :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  refine (Nat.four_pow_lt_mul_centralBinom n (by omega)).trans_le ?_
  rw [mul_assoc]
  conv_lhs => rw [← he]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (smooth_bound (by omega : 2 < n)))

lemma overhead {j b : ℕ} (hj : 4 ≤ j) (hb : 24*b ≤ j) :
    3*b*(2*j + (2*j+1)*Nat.sqrt (2*4^j)) ≤ 4^j := by
  have hpow : j*j ≤ 2^j := by
    clear hb
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ]
      nlinarith
  have he : 4^j = 2^j * 2^j := by rw [← mul_pow]; rfl
  have hs := Nat.sqrt_le (2*4^j)
  rw [he] at hs ⊢
  have ht : Nat.sqrt (2*(2^j*2^j)) ≤ 2*2^j := by nlinarith
  have hpos : 1 ≤ 2^j := Nat.two_pow_pos _
  have hm : 3*b*(6*j+2) ≤ 2^j := by nlinarith
  calc
    _ ≤ 3*b*((6*j+2)*2^j) := Nat.mul_le_mul_left _ (by
      nlinarith [Nat.mul_le_mul_left (2*j+1) ht, Nat.mul_le_mul_left (2*j) hpos])
    _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hm

lemma exponential {j b r g : ℕ} (hj : 4 ≤ j) (hb : 24*b ≤ j) (hr : 3*r < 2*b)
    (h : 4^(4^j) < 4^j * ((2*4^j)^Nat.sqrt (2*4^j) * 4^(2*4^j/3)) * g) :
    2^(r*4^j) < g^b := by
  let n := 4^j
  let E := 2*j + (2*j+1)*Nat.sqrt (2*n) + 2*(2*n/3)
  have e1 : 4^j = 2^(2*j) := by rw [pow_mul]; rfl
  have e2 : 2*n = 2^(2*j+1) := by rw [pow_succ, ← e1, mul_comm]
  have h' : 2^(2*n) < 2^E*g := by
    have e3 : 4^(2*n/3) = 2^(2*(2*n/3)) := by rw [pow_mul]; rfl
    change 4^n < 4^j * ((2*n)^Nat.sqrt (2*n) * 4^(2*n/3)) * g at h
    conv_lhs => rw [pow_mul]
    unfold E
    rw [pow_add, pow_add, pow_mul 2 (2*j+1), ← e2, ← e1, ← e3, mul_assoc (4^j)]
    exact h
  have hl : E*b + r*n ≤ 2*n*b := by
    have ho : 3*b*(2*j + (2*j+1)*Nat.sqrt (2*n)) ≤ n := overhead hj hb
    have hdiv : 3*(2*n/3) ≤ 2*n := by omega
    unfold E
    nlinarith [Nat.mul_le_mul_left n (show 3*r+1 ≤ 2*b from hr), Nat.mul_le_mul_left b hdiv]
  have hp := Nat.pow_lt_pow_left h' (by omega : b ≠ 0)
  rw [mul_pow, ← pow_mul, ← pow_mul] at hp
  by_contra! he
  have hx := Nat.mul_le_mul_left (2^(E*b)) he
  rw [← pow_add] at hx
  exact (not_lt.mpr (hx.trans (Nat.pow_le_pow_right (by decide) hl))) hp

/-- A necessary exponential lower bound on the part of the block
product supported on distinct primes exceeding n. In particular take
r = 13 and b = 20. A violation arbitrarily far out refutes finiteness. -/
theorem growth (hf : {p : ℕ | p.Prime ∧ ¬ InS p}.Finite)
    {r b : ℕ} (hr : 3*r < 2*b) :
    ∃ J : ℕ, ∀ j ≥ J,
  let n := 4^j
  let B := fun (a k : ℕ) => ∑ i ∈ range k, Nat.nth Nat.Prime (a+i)
  let A := ∏ k ∈ Icc 2 (Nat.sqrt (2*n)), ∏ a ∈ Iic ((2*n/k-k)/2),
    if n < B a k ∧ B a k ≤ 2*n then B a k else 1
  let R := n.centralBinom / Nat.gcd n.centralBinom (n.factorial^2)
  2^(r*n) < (Nat.gcd R A)^b := by
  obtain ⟨M, hm⟩ := Set.finite_iff_bddAbove.mp hf
  refine ⟨M + 4 + 24*b, ?_⟩
  intro j hj n B A R
  have hle : j ≤ n := (Nat.lt_two_pow_self (n := j)).le.trans
    (Nat.pow_le_pow_left (by decide : 2 ≤ 4) _)
  apply exponential (by omega : 4 ≤ j) (by omega : 24*b ≤ j) hr
  refine mass (by omega : 4 ≤ n) ?_
  intro p h1 h2 hp
  apply ((blocks n).2 p hp h1 h2).mpr
  by_contra he
  have := hm (show p ∈ {p : ℕ | p.Prime ∧ ¬ InS p} from ⟨hp, he⟩)
  change p ≤ M at this
  omega

lemma primorial_step {n : ℕ} (hn : 0 < n) :
    primorial (2*n) = primorial n * (n.centralBinom / Nat.gcd n.centralBinom (n.factorial^2)) := by
  have he := strip n 1 hn (by decide)
  rw [mul_one] at he
  rw [he, two_mul, primorial_add]
  congr 1
  refine prod_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [mem_filter, mem_Ico, mem_Ioc]
  exact ⟨fun ⟨⟨ha,hb⟩,hp⟩ => ⟨⟨by omega,by omega⟩, hp, hp.not_dvd_one⟩,
    fun ⟨⟨ha,hb⟩,hp,_⟩ => ⟨⟨by omega,by omega⟩,hp⟩⟩

lemma primorial_lower {j b : ℕ} (hj : 4 ≤ j) (hb : 24*b ≤ j) (hb' : 0 < b) :
    2^(2*4^j*b) < 2^(4^j) * (primorial (2*4^j))^b := by
  let n := 4^j
  have hn : 4 ≤ n := hj.trans ((Nat.lt_two_pow_self (n := j)).le.trans
    (Nat.pow_le_pow_left (by decide : 2 ≤ 4) _))
  have hc : n.centralBinom ≤ (2*n)^Nat.sqrt (2*n) * primorial (2*n) := by
    apply cut (by omega) (Nat.centralBinom_pos n) le_rfl
    intro p hp
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    have hf := (hp.dvd_iff_one_le_factorization (Nat.centralBinom_pos n).ne').mp hd
    by_contra! he
    rw [Nat.factorization_centralBinom_eq_zero_of_two_mul_lt he] at hf
    omega
  have ht := (Nat.four_pow_lt_mul_centralBinom n hn).trans_le (Nat.mul_le_mul_left n hc)
  rw [← mul_assoc] at ht
  have hpow := Nat.pow_lt_pow_left ht hb'.ne'
  rw [mul_pow] at hpow
  have e1 : n = 2^(2*j) := by rw [pow_mul]; rfl
  have e2 : 2*n = 2^(2*j+1) := by rw [pow_succ, ← e1, mul_comm]
  have hex : n * (2*n)^Nat.sqrt (2*n) = 2^(2*j + (2*j+1)*Nat.sqrt (2*n)) := by
    rw [pow_add, pow_mul 2 (2*j+1), ← e2, ← e1]
  rw [hex, ← pow_mul 2] at hpow
  have ho : (2*j + (2*j+1)*Nat.sqrt (2*n))*b ≤ n := by
    have hh : 3*b*(2*j + (2*j+1)*Nat.sqrt (2*n)) ≤ n := overhead hj hb
    nlinarith
  rw [pow_mul 2 (2*4^j), pow_mul 2 2]
  exact hpow.trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ho))

lemma frequent_large {r b : ℕ} (hr : r < b) (J : ℕ) :
    ∃ j ≥ J, (primorial (2^j))^b * 2^(r*2^j) < (primorial (2^(j+1)))^b := by
  by_contra! hs
  let C := (primorial (2^J))^b
  have hu : ∀ k ≥ J, (primorial (2^k))^b ≤ C * 2^(r*2^k) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact Nat.le_mul_of_pos_right _ (by positivity)
    | succ k hk ih =>
      refine (hs k hk).trans ((Nat.mul_le_mul_right _ ih).trans ?_)
      rw [mul_assoc, ← pow_add, pow_succ 2 k]
      exact le_of_eq (by ring_nf)
  let j := C+J+4+24*b
  have hj : 4 ≤ j := by unfold j; omega
  have hb : 24*b ≤ j := by unfold j; omega
  have hl := primorial_lower hj hb (by omega : 0 < b)
  have hv := hu (2*j+1) (by unfold j; omega)
  rw [pow_succ, pow_mul, show (2:ℕ)^2=4 by rfl, mul_comm (4^j)] at hv
  have hC : C ≤ 2^(4^j) := by
    have h1 := (Nat.lt_two_pow_self (n := j)).le
    have h2 := Nat.pow_le_pow_left (by decide : 2 ≤ 4) j
    exact (Nat.lt_two_pow_self (n := C)).le.trans
      (Nat.pow_le_pow_right (by decide) ((show C ≤ j by unfold j; omega).trans (h1.trans h2)))
  have ht := (Nat.mul_le_mul_left (2^(4^j)) (hv.trans (Nat.mul_le_mul_right _ hC)))
  rw [← pow_add, ← pow_add] at ht
  exact (not_lt.mpr (ht.trans (Nat.pow_le_pow_right (by decide)
    (by nlinarith [Nat.mul_le_mul_left (2*4^j) (show r+1 ≤ b from hr)])))) hl

/-- Stronger threshold on a subsequence. If the answer is yes, the
base-two logarithm of the rough gcd divided by n exceeds every fixed
rational in [0,1) for arbitrarily large dyadic n. The argument
telescopes the primorial increments and uses the central binomial
lower bound at powers of four (n = 4^j). -/
theorem frequent_growth (hf : {p : ℕ | p.Prime ∧ ¬ InS p}.Finite)
    {r b : ℕ} (hr : r < b) (J : ℕ) :
    ∃ j ≥ J,
  let n := 2^j
  let B := fun (a k : ℕ) => ∑ i ∈ range k, Nat.nth Nat.Prime (a+i)
  let A := ∏ k ∈ Icc 2 (Nat.sqrt (2*n)), ∏ a ∈ Iic ((2*n/k-k)/2),
    if n < B a k ∧ B a k ≤ 2*n then B a k else 1
  let R := n.centralBinom / Nat.gcd n.centralBinom (n.factorial^2)
  2^(r*n) < (Nat.gcd R A)^b := by
  obtain ⟨M, hm⟩ := Set.finite_iff_bddAbove.mp hf
  obtain ⟨j, hj, he⟩ := frequent_large hr (M+J)
  refine ⟨j, by omega, ?_⟩
  intro n B A R
  have hle : j ≤ n := (Nat.lt_two_pow_self (n := j)).le
  have hn : 0 < n := Nat.two_pow_pos _
  have hd : R ∣ A := by
    apply saturated hn
    intro p h1 h2 hp
    apply ((blocks n).2 p hp h1 h2).mpr
    by_contra h
    have := hm (show p ∈ {p : ℕ | p.Prime ∧ ¬ InS p} from ⟨hp, h⟩)
    change p ≤ M at this
    omega
  rw [Nat.gcd_eq_left hd]
  rw [pow_succ, mul_comm (2^j), primorial_step hn, mul_pow] at he
  exact (Nat.lt_of_mul_lt_mul_left he)

lemma window_test (h : H1) {n : ℕ} (hn : 0 < n) :
  let B := fun (a k : ℕ) => ∑ i ∈ range k, Nat.nth Nat.Prime (a+i)
  let A := ∏ k ∈ Icc 2 (Nat.sqrt (2*n)), ∏ a ∈ Iic ((2*n/k-k)/2),
    if n < B a k ∧ B a k ≤ 2*n then B a k else 1
  n.centralBinom < (n+1) * Nat.gcd n.centralBinom (n.factorial ^ 2 * A) ↔
    ∀ p : ℕ, n < p → p ≤ 2*n → p.Prime → InS p := by
  classical
  intro B A
  let S := (Ioc n (2*n)).filter (fun p => p.Prime ∧ ¬ InS p)
  have hg := Nat.gcd_pos_of_pos_left (n.factorial ^ 2 * A) (Nat.centralBinom_pos n)
  have he : n.centralBinom / Nat.gcd n.centralBinom (n.factorial ^ 2 * A) =
      ∏ p ∈ S, p := missing_product h hn
  rw [← Nat.div_lt_iff_lt_mul hg, he]
  constructor
  · intro hl p h1 h2 hp
    by_contra ht
    have hm : p ∈ S := mem_filter.mpr ⟨mem_Ioc.mpr ⟨h1, h2⟩, hp, ht⟩
    have hd : p ∣ ∏ q ∈ S, q := dvd_prod_of_mem _ hm
    have hpos : 0 < ∏ q ∈ S, q := prod_pos (fun _ hq => (mem_filter.mp hq).2.1.pos)
    have := Nat.le_of_dvd hpos hd
    omega
  · intro hall
    have hs : S = ∅ := by
      refine eq_empty_of_forall_notMem fun p hp => ?_
      obtain ⟨hw, hp', hf⟩ := mem_filter.mp hp
      obtain ⟨h1, h2⟩ := mem_Ioc.mp hw
      exact hf (hall p h1 h2 hp')
    rw [hs, prod_empty]
    omega

theorem necessary (h : {p : ℕ | p.Prime ∧ ¬ InS p}.Finite) : H2 := by
  obtain ⟨M, hm⟩ := Set.finite_iff_bddAbove.mp h
  refine ⟨M, fun j hj => (window_test strip (by positivity : 0 < 2^j)).mpr ?_⟩
  intro p h1 _ hp
  by_contra he
  exact (not_lt.mpr (hm (show p ∈ {p : ℕ | p.Prime ∧ ¬ InS p} from ⟨hp, he⟩)))
    (lt_of_le_of_lt (hj.trans (Nat.lt_two_pow_self (n := j)).le) h1)

theorem main : H1 → H2 → type_of% @OMA.S_mse_2021539.main := by
  rintro h ⟨J, hj⟩
  refine (Set.finite_Iic (2^J)).subset ?_
  rintro p ⟨hp, he⟩
  rw [Set.mem_Iic]
  by_contra! hlarge
  let j := Nat.log 2 (p-1)
  have h1 : 2^j ≤ p-1 := Nat.pow_log_le_self 2 (by have := hp.two_le; omega)
  have h2 : p-1 < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hJ : J ≤ j := Nat.le_log_of_pow_le (by decide) (by omega)
  rw [pow_succ, mul_comm] at h2
  exact he ((window_test h (by positivity : 0 < 2^j)).mp (hj j hJ) p (by omega) (by omega) hp)

end OMA.R_mse_2021539_R2

