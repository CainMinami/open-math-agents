import OMAReductions.R_oeis_a232442_R1
import Mathlib

-- Credit: @kumagi
-- Source: https://oeis.org/A232442
-- A232442.R1.H2. Separate prime gaps from additive representation.

namespace OMA.R_oeis_a232442_R1_H2_R1

open Finset ArithmeticFunction

/-- Special twin ranks alone must meet every window around n. The
multiplicative width D is the largest squarefree divisor count up to n. -/
def H1 : Prop := ∀ n : ℕ, 611 < n →
    let D := (range (n+1)).sup fun j => 2^j.primeFactors.card
    ∃ m : ℕ, 6 ∣ m ∧ n ≤ D*m ∧ m ≤ D*n ∧
      (m * Nat.nth Nat.Prime (m-1) - 1).Prime ∧ (m * Nat.nth Nat.Prime (m-1) + 1).Prime

/-- Given a nonempty window, some special twin rank in it must also
lie in the image of the additive map on positive splits of n. -/
def H2 : Prop := ∀ n : ℕ, 611 < n →
    let D := (range (n+1)).sup fun j => 2^j.primeFactors.card
    (∃ m : ℕ, 6 ∣ m ∧ n ≤ D*m ∧ m ≤ D*n ∧
      (m * Nat.nth Nat.Prime (m-1) - 1).Prime ∧ (m * Nat.nth Nat.Prime (m-1) + 1).Prime) →
    ∃ m : ℕ, 6 ∣ m ∧ n ≤ D*m ∧ m ≤ D*n ∧
      (m * Nat.nth Nat.Prime (m-1) - 1).Prime ∧ (m * Nat.nth Nat.Prime (m-1) + 1).Prime ∧
      ∃ k b : ℕ, 0 < k ∧ 0 < b ∧ k+b = n ∧
        (2 < b ∨ ∃ t : ℕ, k = t^2 ∨ k = 2*t^2) ∧ m = sigma 1 k + b.totient

lemma leSigma (k : ℕ) (hk : 0 < k) : k ≤ sigma 1 k := by
  rw [sigma_one_apply]
  exact single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i)
    (Nat.mem_divisors_self k hk.ne')

lemma geom (p : ℕ) (hp : 2 ≤ p) (i : ℕ) :
    (∑ j ∈ range (i+1), p^j) + 1 ≤ 2*p^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ,pow_succ]
    have := Nat.mul_le_mul_left (p^i) hp
    omega

lemma sigmaBound (k : ℕ) : sigma 1 k ≤ 2^k.primeFactors.card * k := by
  induction k using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p e hp =>
    cases e with
    | zero => simp
    | succ i =>
      rw [sigma_one_apply_prime_pow hp,Nat.primeFactors_prime_pow (by omega) hp]
      simpa using (Nat.le_of_succ_le (geom p hp.two_le (i+1)))
  | coprime a b ha hb h ia ib =>
    rw [isMultiplicative_sigma.map_mul_of_coprime h,
      Nat.primeFactors_mul (by omega) (by omega),
      card_union_of_disjoint h.disjoint_primeFactors,pow_add]
    convert Nat.mul_le_mul ia ib using 1
    ring

lemma totientBound (k : ℕ) : k ≤ 2^k.primeFactors.card * k.totient := by
  have pos : 0 < ∏ p ∈ k.primeFactors, (p-1) := by
    apply prod_pos
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  apply (Nat.mul_le_mul_right_iff pos).mp
  rw [← Nat.totient_mul_prod_primeFactors,mul_right_comm _ k.totient,mul_comm _ k.totient]
  apply Nat.mul_le_mul_left
  rw [← prod_const,← prod_mul_distrib]
  apply prod_le_prod' _
  intro p hp
  have := (Nat.prime_of_mem_primeFactors hp).two_le
  omega

theorem envelope {n k b : ℕ} (hk : 0 < k) (e : k+b = n) :
    let D := (range (n+1)).sup fun j => 2^j.primeFactors.card
    n ≤ D*(sigma 1 k + b.totient) ∧ sigma 1 k + b.totient ≤ D*n := by
  let D := (range (n+1)).sup fun j => 2^j.primeFactors.card
  have le (j : ℕ) (hj : j ≤ n) : 2^j.primeFactors.card ≤ D :=
    le_sup (f := fun i : ℕ => 2^i.primeFactors.card) (mem_range.mpr (by omega : j < n+1))
  have one : 1 ≤ D := le_trans (by simp) (le 0 (Nat.zero_le _))
  change n ≤ D*_ ∧ _ ≤ D*n
  rw [← e,mul_add,mul_add]
  constructor
  · exact Nat.add_le_add ((leSigma _ hk).trans (Nat.le_mul_of_pos_left _ one))
      ((totientBound b).trans (Nat.mul_le_mul_right _ (le b (by omega))))
  exact Nat.add_le_add ((sigmaBound k).trans (Nat.mul_le_mul_right _ (le k (by omega))))
    ((Nat.totient_le b).trans (Nat.le_mul_of_pos_left _ one))

/-- The small factors below 2^r cost a constant, and each remaining
factor pays for a copy of 2^r. -/
lemma widthPoint (r j : ℕ) (hj : 0 < j) :
    (2^j.primeFactors.card)^r ≤ (2^r)^(2^r) * j := by
  let A := j.primeFactors.filter fun p => p < 2^r
  let B := j.primeFactors.filter fun p => ¬ p < 2^r
  have ha : A.card ≤ 2^r := by
    have sub : A ⊆ range (2^r) := fun p hp => mem_range.mpr (mem_filter.mp hp).2
    simpa using card_le_card sub
  have hb : (2^r)^B.card ≤ j := by
    calc
      _ = ∏ _p ∈ B, 2^r := by rw [prod_const]
      _ ≤ ∏ p ∈ B, p := prod_le_prod' (fun p hp => le_of_not_gt (mem_filter.mp hp).2)
      _ ≤ ∏ p ∈ j.primeFactors, p := prod_le_prod_of_subset_of_one_le'
        (filter_subset _ _) (fun p hp _ => Nat.pos_of_mem_primeFactors hp)
      _ ≤ j := Nat.le_of_dvd hj (Nat.prod_primeFactors_dvd _)
  have e : A.card + B.card = j.primeFactors.card := card_filter_add_card_filter_not _
  rw [← pow_mul,mul_comm, pow_mul,← e,pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by positivity) ha) hb

theorem width (n r : ℕ) (hn : 0 < n) :
    ((range (n+1)).sup fun j => 2^j.primeFactors.card)^r ≤ (2^r)^(2^r) * n := by
  obtain ⟨j,hj,e⟩ := exists_mem_eq_sup (range (n+1)) (by simp)
    (fun j => (2:ℕ)^j.primeFactors.card)
  rw [e]
  by_cases z : j = 0
  · subst j
    simp only [Nat.primeFactors_zero,card_empty,pow_zero,one_pow]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  exact (widthPoint r j (by omega)).trans
    (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (mem_range.mp hj)))

/-- For every fixed d the gap hypothesis forces a special twin rank
strictly between consecutive powers of every sufficiently large base. -/
theorem powerIntervals (h : H1) (d : ℕ) :
    ∃ A : ℕ, ∀ x : ℕ, A < x → ∃ m : ℕ, x^d < m ∧ m < x^(d+1) ∧
      (m * Nat.nth Nat.Prime (m-1) - 1).Prime ∧ (m * Nat.nth Nat.Prime (m-1) + 1).Prime := by
  let r := 3*(d+1)+1
  let C := (2^r)^(2^r)
  refine ⟨(C+612)^2,?_⟩
  intro x hx
  let s := Nat.sqrt x
  have big : C+612 ≤ s := Nat.le_sqrt.mpr (by rw [← sq]; exact hx.le)
  have sqlo : s*s ≤ x := Nat.sqrt_le x
  have sqhi : x < (s+1)*(s+1) := Nat.lt_succ_sqrt x
  have hs : 4 ≤ s := by omega
  have hx0 : 0 < x := by nlinarith
  have xs : x ≤ s^3 := by
    have z : (s+1)*(s+1) ≤ s^2*4 := by nlinarith
    rw [pow_succ]
    exact sqhi.le.trans (z.trans (Nat.mul_le_mul_left _ hs))
  let n := x^d*s
  let D := (range (n+1)).sup fun j => 2^j.primeFactors.card
  have sn : s ≤ n := Nat.le_mul_of_pos_left _ (pow_pos hx0 _)
  have hn : 611 < n := by omega
  have upper : n ≤ x^(d+1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  have narrow : D < s := by
    have b : D^r < s^r := calc
      _ ≤ C*n := width n r (by omega)
      _ ≤ C*x^(d+1) := Nat.mul_le_mul_left _ upper
      _ ≤ C*(s^3)^(d+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left xs _)
      _ < s*(s^3)^(d+1) := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = s^r := by unfold r; rw [pow_succ s (3*(d+1)),pow_mul s 3 (d+1),mul_comm]
    by_contra! w
    exact b.not_ge (Nat.pow_le_pow_left w _)
  obtain ⟨m,_,lo,hi,pr⟩ := h n hn
  change n ≤ D*m at lo
  change m ≤ D*n at hi
  refine ⟨m,?_,?_,pr⟩
  · by_contra! w
    have : D*m < n := calc
      _ ≤ D*x^d := Nat.mul_le_mul_left _ w
      _ < s*x^d := Nat.mul_lt_mul_of_pos_right narrow (by positivity)
      _ = n := mul_comm _ _
    omega
  calc
    m ≤ D*n := hi
    _ < s*n := Nat.mul_lt_mul_of_pos_right narrow (by omega)
    _ = x^d*(s*s) := by unfold n; ring
    _ ≤ x^d*x := Nat.mul_le_mul_left _ sqlo
    _ = x^(d+1) := (pow_succ _ _).symm

lemma modSix {m : ℕ} (hm : 2 < m)
    (a : (m * Nat.nth Nat.Prime (m-1) - 1).Prime)
    (b : (m * Nat.nth Nat.Prime (m-1) + 1).Prime) : 6 ∣ m := by
  let p := Nat.nth Nat.Prime (m-1)
  have hp : p.Prime := Nat.prime_nth_prime _
  have gt : 3 < p := by unfold p; have := Nat.add_two_le_nth_prime (m-1); omega
  have gt' : 6 < m*p := by nlinarith
  change (m*p-1).Prime at a
  change (m*p+1).Prime at b
  have na : ¬ 3 ∣ m*p-1 := fun e => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three a).mp e
    omega
  have nb : ¬ 3 ∣ m*p+1 := fun e => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three b).mp e
    omega
  have no : ¬ 3 ∣ p := fun e => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp e
    omega
  have ev : ¬ 2 ∣ p := by have := hp.eq_two_or_odd; omega
  have := b.eq_two_or_odd
  have dv2 := (Nat.prime_two.dvd_mul.mp (show 2 ∣ m*p by omega)).resolve_right ev
  have d : 3 ∣ m*p := by
    let i := m*p / 3
    have h : 3*i ≤ m*p ∧ m*p < 3*i+3 := by unfold i; omega
    rcases (show m*p = 3*i ∨ m*p = 3*i+1 ∨ m*p = 3*i+2 by omega) with e|e|e
    · exact ⟨i,e⟩
    · exact (na ⟨i,by omega⟩).elim
    · exact (nb ⟨i+1,by omega⟩).elim
  have dv3 := (Nat.prime_three.dvd_mul.mp d).resolve_right no
  exact (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd dv2 dv3

lemma sigmaOdd (k : ℕ) (h : Odd (sigma 1 k)) :
    ∃ t : ℕ, k = t^2 ∨ k = 2*t^2 := by
  induction k using Nat.recOnPrimeCoprime with
  | zero => exact ⟨0,Or.inl rfl⟩
  | prime_pow p i hp =>
    rcases hp.eq_two_or_odd with rfl|ho
    · rcases Nat.even_or_odd i with ⟨j,e⟩ | ⟨j,e⟩
      · exact ⟨2^j,Or.inl (by rw [e,pow_add,sq])⟩
      · exact ⟨2^j,Or.inr (by rw [e,pow_succ,mul_comm 2 j,pow_mul,mul_comm])⟩
    have op : Odd p := Nat.odd_iff.mpr ho
    rw [sigma_one_apply_prime_pow hp,Finset.odd_sum_iff_odd_card_odd,
      filter_true_of_mem (fun j _ => op.pow),card_range] at h
    obtain ⟨j,e⟩ : Even i := Nat.even_iff.mpr (by have := Nat.odd_iff.mp h; omega)
    exact ⟨p^j,Or.inl (by rw [e,pow_add,sq])⟩
  | coprime a b _ _ hc ia ib =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hc] at h
    obtain ⟨u,hu|hu⟩ := ia (Nat.Odd.of_mul_left h)
    · obtain ⟨v,hv|hv⟩ := ib (Nat.Odd.of_mul_right h)
      · exact ⟨u*v,Or.inl (by rw [hu,hv];ring)⟩
      · exact ⟨u*v,Or.inr (by rw [hu,hv];ring)⟩
    obtain ⟨v,hv|hv⟩ := ib (Nat.Odd.of_mul_right h)
    · exact ⟨u*v,Or.inr (by rw [hu,hv];ring)⟩
    exact ⟨2*u*v,Or.inl (by rw [hu,hv];ring)⟩

/-- A direct Chebyshev estimate at a power, using log x ≤ 2√x.
One extra power of the base suffices to go from rank to prime. -/
lemma primeAtPower (x d : ℕ) (hx : (4*(d+3))^2 ≤ x) :
    x^d ≤ Nat.primeCounting (x^(d+1)) := by
  have hx' : (4*((d:ℝ)+3))^2 ≤ x := by exact_mod_cast hx
  have h2 : (2:ℝ) ≤ x := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have pos : (0:ℝ) < x := by linarith
  have l : Real.log x ≤ 2*Real.sqrt x := by
    have a := Real.log_sqrt pos.le
    have b := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr pos)
    linarith
  have c : 4*((d:ℝ)+3) ≤ Real.sqrt x := (Real.le_sqrt (by positivity) pos.le).mpr hx'
  have b : ((d:ℝ)+3)*Real.log x ≤ (x:ℝ)*Real.log 2 := by
    have u := mul_le_mul_of_nonneg_left l (show (0:ℝ) ≤ d+3 by positivity)
    have v := mul_le_mul_of_nonneg_right c (Real.sqrt_nonneg (x:ℝ))
    have w := mul_le_mul_of_nonneg_left
      (show (1:ℝ)/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) pos.le
    nlinarith [Real.sq_sqrt pos.le]
  have g : (1:ℝ) < (x:ℝ)^(d+1) := one_lt_pow₀ (by linarith) (by omega)
  have z : Real.log ((x:ℝ)^(d+1)+1) ≤ ((d:ℝ)+2)*Real.log x := by
    have z' : (x:ℝ)^(d+1)+1 ≤ (x:ℝ)^(d+2) := by
      rw [pow_succ _ (d+1)]
      nlinarith
    simpa [Real.log_pow] using Real.log_le_log (by positivity) z'
  have q := Chebyshev.pi_ge (x^(d+1))
  rw [Nat.cast_pow] at q
  suffices (x:ℝ)^d ≤ (Nat.primeCounting (x^(d+1)) : ℝ) by exact_mod_cast this
  apply le_trans _ q
  rw [le_div_iff₀ (Real.log_pos g),Real.log_pow,Nat.cast_add,Nat.cast_one,pow_succ]
  rw [pow_succ] at z
  have w := mul_le_mul_of_nonneg_left b (show (0:ℝ) ≤ (x:ℝ)^d by positivity)
  have f : (d:ℝ)+2 ≤ 2*(x:ℝ)^d := by
    cases d with
    | zero => simp
    | succ j =>
      have : (x:ℝ) ≤ (x:ℝ)^(j+1) := le_self_pow₀ (by linarith) (by omega)
      push_cast at *
      nlinarith
  have i := mul_le_mul_of_nonneg_right f (Real.log_nonneg (by linarith : (1:ℝ) ≤ x))
  linarith

lemma sixthRoot (x : ℕ) : ∃ y : ℕ, y^6 ≤ x ∧ x < (y+1)^6 := by
  have h : ∃ j : ℕ, x < j^6 := ⟨x+1,lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_pow (by decide))⟩
  have spec := Nat.find_spec h
  have nz : Nat.find h ≠ 0 := by
    intro e
    rw [e] at spec
    simp at spec
  refine ⟨Nat.find h - 1,?_,by rwa [Nat.sub_add_cancel (by omega)]⟩
  by_contra! w
  have := Nat.find_min' h w
  omega

/-- Not just ranks. Every sufficiently large power interval contains
both members of one of the prescribed twin pairs, assuming H1 alone. -/
theorem twinIntervals (h : H1) (d : ℕ) :
    ∃ A : ℕ, ∀ x : ℕ, A < x → ∃ m : ℕ,
      x^d < m * Nat.nth Nat.Prime (m-1) - 1 ∧
      m * Nat.nth Nat.Prime (m-1) + 1 < x^(d+1) ∧
      (m * Nat.nth Nat.Prime (m-1) - 1).Prime ∧ (m * Nat.nth Nat.Prime (m-1) + 1).Prime := by
  obtain ⟨B,H⟩ := powerIntervals h (3*d+1)
  let T := B + 64^d + (4*(3*d+2+3))^2 + 2
  refine ⟨T^6,?_⟩
  intro x hx
  obtain ⟨y,lo,hi⟩ := sixthRoot x
  have big : T ≤ y := by
    by_contra! small
    exact (hx.trans hi).not_ge (Nat.pow_le_pow_left small 6)
  unfold T at big
  have hy : 2 ≤ y := le_trans (Nat.le_add_left _ _) big
  have b0 : B < y := lt_of_lt_of_le (lt_of_le_of_lt
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    (Nat.lt_add_of_pos_right (by decide))) big
  have b1 : 64^d ≤ y := le_trans (((Nat.le_add_left _ _).trans
    (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)) big
  obtain ⟨m,ml,mu,pr⟩ := H y b0
  have c := primeAtPower y (3*d+2) (le_trans
    ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) big)
  have pm : Nat.nth Nat.Prime (m-1) ≤ y^(3*d+3) := by
    have lt : m-1 < Nat.primeCounting (y^(3*d+3)) :=
      lt_of_lt_of_le (lt_of_le_of_lt (Nat.sub_le m 1) mu) c
    exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count lt)
  have mp : m < Nat.nth Nat.Prime (m-1) := by
    have := Nat.add_two_le_nth_prime (m-1)
    omega
  refine ⟨m,?_,?_,pr⟩
  · have xx : x ≤ 64*y^6 := calc
      x ≤ (y+1)^6 := hi.le
      _ ≤ (2*y)^6 := Nat.pow_le_pow_left (by omega) _
      _ = 64*y^6 := by ring
    have a : x^d ≤ (y^(3*d+1))^2 := calc
      x^d ≤ (64*y^6)^d := Nat.pow_le_pow_left xx _
      _ = 64^d * (y^6)^d := mul_pow _ _ _
      _ ≤ y^2 * (y^6)^d := Nat.mul_le_mul_right _
        (b1.trans (Nat.le_pow (by decide)))
      _ = (y^(3*d+1))^2 := by ring
    have b := Nat.pow_lt_pow_left ml (by decide : 2 ≠ 0)
    rw [sq m] at b
    have := Nat.mul_lt_mul_of_pos_left mp (show 0 < m by omega)
    omega
  have a : m * Nat.nth Nat.Prime (m-1) < y^(6*d+5) := calc
    _ ≤ m * y^(3*d+3) := Nat.mul_le_mul_left _ pm
    _ < y^(3*d+2) * y^(3*d+3) := Nat.mul_lt_mul_of_pos_right mu (by positivity)
    _ = y^(6*d+5) := by ring
  have b : y^(6*d+5) < x^(d+1) := calc
    _ < y^(6*(d+1)) := Nat.pow_lt_pow_right (by omega) (by omega)
    _ = (y^6)^(d+1) := pow_mul _ _ _
    _ ≤ x^(d+1) := Nat.pow_le_pow_left lo _
  omega

/-- All actual witnesses satisfy both local filters and the two
inequalities in the prime-only problem. -/
lemma witness {n k b m : ℕ} (hn : 611 < n) (hk : 0 < k) (hb : 0 < b)
    (eq : k+b = n) (e : m = sigma 1 k + b.totient)
    (a : (m * Nat.nth Nat.Prime (m-1) - 1).Prime)
    (c : (m * Nat.nth Nat.Prime (m-1) + 1).Prime) :
    let D := (range (n+1)).sup fun j => 2^j.primeFactors.card
    6 ∣ m ∧ n ≤ D*m ∧ m ≤ D*n ∧ (2 < b ∨ ∃ t : ℕ, k = t^2 ∨ k = 2*t^2) := by
  have low := leSigma k hk
  have pos := Nat.totient_pos.mpr hb
  have hm : 2 < m := by
    by_cases h : 2 < b
    · have := even_iff_two_dvd.mp (Nat.totient_even h)
      omega
    omega
  have six := modSix hm a c
  have bound := envelope hk eq
  dsimp only at bound ⊢
  rw [← e] at bound
  refine ⟨six,bound.1,bound.2,?_⟩
  by_cases h : 2 < b
  · exact Or.inl h
  have one : b.totient = 1 := by
    interval_cases b <;> simp
  exact Or.inr (sigmaOdd k (Nat.odd_iff.mpr (by omega)))

theorem necessary (h : OMA.R_oeis_a232442_R1.H2) : H1 ∧ H2 := by
  have choose (n : ℕ) (hn : 611 < n) :
      let D := (range (n+1)).sup fun j => 2^j.primeFactors.card
      ∃ m : ℕ, 6 ∣ m ∧ n ≤ D*m ∧ m ≤ D*n ∧
        (m * Nat.nth Nat.Prime (m-1) - 1).Prime ∧ (m * Nat.nth Nat.Prime (m-1) + 1).Prime ∧
        ∃ k b : ℕ, 0 < k ∧ 0 < b ∧ k+b = n ∧
          (2 < b ∨ ∃ t : ℕ, k = t^2 ∨ k = 2*t^2) ∧ m = sigma 1 k + b.totient := by
    obtain ⟨k,m,hk,lt,e,a,c⟩ := h n hn
    have hb : 0 < n-k := by omega
    have eq : k+(n-k) = n := by omega
    obtain ⟨dv,lo,hi,shape⟩ := witness hn hk hb eq e a c
    exact ⟨m,dv,lo,hi,a,c,k,n-k,hk,hb,eq,shape,e⟩
  refine ⟨?_,fun n hn _ => choose n hn⟩
  intro n hn
  obtain ⟨m,dv,lo,hi,a,c,_⟩ := choose n hn
  exact ⟨m,dv,lo,hi,a,c⟩

theorem main : H1 → H2 → OMA.R_oeis_a232442_R1.H2 := by
  intro h1 h2 n hn
  obtain ⟨m,_,_,_,a,c,k,b,hk,hb,eq,_,e⟩ := h2 n hn (h1 n hn)
  exact ⟨k,m,hk,by omega,by rw [show n-k = b by omega,e],a,c⟩

theorem equivalent : OMA.R_oeis_a232442_R1.H2 ↔ H1 ∧ H2 :=
  ⟨necessary,fun h => main h.1 h.2⟩

/-- The infinitude implication in the OEIS comments, for the actual
lower members of the twin pairs. -/
theorem specialTwins (h : OMA.R_oeis_a232442_R1.H2) :
    Set.Infinite {p : ℕ | p.Prime ∧ (p+2).Prime ∧
      ∃ m : ℕ, p+1 = m * Nat.nth Nat.Prime (m-1)} := by
  obtain ⟨A,w⟩ := twinIntervals (necessary h).1 1
  refine Set.infinite_iff_exists_gt.mpr ?_
  intro B
  obtain ⟨m,lo,_,a,b⟩ := w (A+B+1) (by omega)
  rw [pow_one] at lo
  refine ⟨_,⟨a,?_,m,by omega⟩,by omega⟩
  rwa [show m * Nat.nth Nat.Prime (m-1) - 1 + 2 =
    m * Nat.nth Nat.Prime (m-1) + 1 by omega]

end OMA.R_oeis_a232442_R1_H2_R1

