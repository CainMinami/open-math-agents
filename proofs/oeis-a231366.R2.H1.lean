import OMAReductions.R_oeis_a231366_R2
import Mathlib

open Finset ArithmeticFunction OMA.S_oeis_a231366

private theorem geo_scale {p : ℕ} (hp : p.Prime) (a : ℕ) :
    sigma 1 (p^a) * (p-1) + 1 = p^(a+1) := by
  rw [sigma_one_apply_prime_pow hp]
  have h := hp.one_lt
  induction a with
  | zero => simp; omega
  | succ a ih =>
    rw [sum_range_succ, Nat.add_mul, pow_succ p (a+1)]
    have := Nat.mul_sub_left_distrib (p^(a+1)) p 1
    rw [Nat.mul_one] at this
    have hl := Nat.mul_le_mul_left (p^(a+1)) (by omega : 1 ≤ p)
    rw [Nat.mul_one] at hl
    omega


theorem sigma_bound {q Q : ℕ} (hq : q.Prime) (hQ : 1 ≤ Q) (le : Q ≤ q) (a : ℕ) :
    (Q-1)*sigma 1 (q^a) < Q*q^a := by
  have geo := geo_scale hq a
  rw [pow_succ] at geo
  have low : q^a ≤ sigma 1 (q^a) := by
    rw [sigma_one_apply_prime_pow hq]
    exact single_le_sum (f := fun i => q^i) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  have qt : q-1+1 = q := by omega
  have Qt : Q-1+1 = Q := by omega
  have h1 := congrArg (fun r => r * sigma 1 (q^a)) qt
  have h2 := congrArg (fun r => r * sigma 1 (q^a)) Qt
  nlinarith


private theorem odd_count {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (s : Finset ℕ)
    (small : ∀ x ∈ s, x < p) (odd : ∀ x ∈ s, Nat.Prime x ∧ x ≠ 2) :
    2*s.card+3 ≤ p := by
  have ho := hp.eq_two_or_odd.resolve_left h2
  have cnt : s.card ≤ (Ico 1 (p/2)).card := by
    apply card_le_card_of_injOn (fun x => x/2)
    · intro x hx
      obtain ⟨pr,ne⟩ := odd x hx
      have := pr.two_le
      have := pr.eq_two_or_odd.resolve_left ne
      have := small x hx
      exact mem_Ico.mpr (show 1 ≤ x/2 ∧ x/2 < p/2 by omega)
    · intro x hx y hy he
      have := (odd x hx).1.eq_two_or_odd.resolve_left (odd x hx).2
      have := (odd y hy).1.eq_two_or_odd.resolve_left (odd y hy).2
      dsimp at he
      omega
  rw [Nat.card_Ico] at cnt
  have := hp.two_le
  omega

private theorem scale_step {A B X Y t : ℕ} (h : A^2 ≤ (2*t+1)*B^2)
    (g : (2*t+2)*X ≤ (2*t+3)*Y) :
    (X*A)^2 ≤ (2*(t+1)+1)*(Y*B)^2 := by
  have step : (2*t+3)*(2*t+1) ≤ (2*t+2)^2 := by nlinarith
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2*t+2)^2)
  calc
    _ = ((2*t+2)*X)^2 * A^2 := by ring
    _ ≤ ((2*t+3)*Y)^2 * ((2*t+1)*B^2) := Nat.mul_le_mul (Nat.pow_le_pow_left g 2) h
    _ = ((2*t+3)*(2*t+1))*((2*(t+1)+1)*(Y*B)^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ step

theorem odd_product (s : Finset ℕ) (e : ℕ → ℕ) (odd : ∀ x ∈ s, Nat.Prime x ∧ x ≠ 2) :
    (∏ q ∈ s, sigma 1 (q^e q))^2 ≤ (2*s.card+1)*(∏ q ∈ s, q^e q)^2 := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert p s lt ih =>
    have np : p ∉ s := fun h => (lt p h).false
    obtain ⟨pr,ne⟩ := odd p (mem_insert_self _ _)
    have sub : ∀ x ∈ s, Nat.Prime x ∧ x ≠ 2 := fun x h => odd x (mem_insert_of_mem h)
    have b := odd_count pr ne s lt sub
    have g := sigma_bound pr (by omega : 1 ≤ 2*s.card+3) b (e p)
    rw [prod_insert np,prod_insert np,card_insert_of_notMem np]
    exact scale_step (ih sub) g.le

theorem sigma_limits {n : ℕ} (hn : n ≠ 0) : n ≤ sigma 1 n ∧ 2*sigma 1 n ≤ n*(n+1) := by
  rw [sigma_one_apply]
  constructor
  · rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  · have h : ∑ d ∈ n.divisors, d ≤ ∑ d ∈ range (n+1), d := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
      intro d hd
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)))
    have t : ∀ k : ℕ, 2*(∑ d ∈ range (k+1), d) = k*(k+1) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [sum_range_succ, Nat.mul_add, ih]; ring
    exact (Nat.mul_le_mul_left 2 h).trans_eq (t n)

theorem divisor_bound {m : ℕ} (hm : m ≠ 0) :
    (sigma 1 m)^2 ≤ (if 2 ∣ m then 4*(2*m.primeFactors.card-1)
      else 2*m.primeFactors.card+1)*m^2 := by
  have S : sigma 1 m = ∏ q ∈ m.primeFactors, sigma 1 (q^m.factorization q) := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm]
    apply prod_congr rfl
    intro q hq
    rw [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hq)]
    simp only [mul_one]
  have M := Nat.prod_primeFactors_pow_factorization hm
  rw [S]
  split_ifs with h
  · have h2 : 2 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h,hm⟩
    have cut := odd_product (m.primeFactors.erase 2) m.factorization (by
      intro x hx
      exact ⟨Nat.prime_of_mem_primeFactors (mem_erase.mp hx).2,(mem_erase.mp hx).1⟩)
    have two : sigma 1 (2^m.factorization 2) ≤ 2*2^m.factorization 2 := by
      simpa using (sigma_bound Nat.prime_two (by decide : 1 ≤ 2) le_rfl (m.factorization 2)).le
    have both := Nat.mul_le_mul cut (Nat.pow_le_pow_left two 2)
    rw [← prod_erase_mul _ _ h2]
    rw [← prod_erase_mul _ _ h2] at M
    have card := card_erase_add_one h2
    have eq : 2*m.primeFactors.card-1 = 2*(m.primeFactors.erase 2).card+1 := by omega
    rw [eq,mul_pow]
    refine both.trans_eq ?_
    conv_rhs => rhs; rw [M]
    ring
  · have cut := odd_product m.primeFactors m.factorization (by
      intro x hx
      exact ⟨Nat.prime_of_mem_primeFactors hx,fun eq => h (eq ▸ Nat.dvd_of_mem_primeFactors hx)⟩)
    conv_rhs => rhs; rw [M]
    exact cut

theorem collision_eq {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (he : antisigma n = antisigma m) :
    2*sigma 1 m + n*(n+1) = 2*sigma 1 n + m*(m+1) := by
  have h (k : ℕ) (hk : 0 < k) : 2*antisigma k + 2*sigma 1 k = k*(k+1) := by
    have div : 2 ∣ k*(k+1) := by
      rcases Nat.even_or_odd k with e|e
      · exact dvd_mul_of_dvd_left e.two_dvd _
      · exact dvd_mul_of_dvd_right e.add_one.two_dvd _
    have := Nat.div_mul_cancel div
    have := (sigma_limits hk.ne').2
    unfold antisigma
    omega
  have := h n hn
  have := h m hm
  omega


theorem two_factor {q e : ℕ} (pr : q.Prime) (ne : q ≠ 2) (od : e%2 = 1) :
    2 ∣ sigma 1 (q^e) := by
  have odd := pr.eq_two_or_odd.resolve_left ne
  have h : ∀ a : ℕ, (∑ i ∈ range a, q^i) % 2 = a % 2 := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      rw [sum_range_succ,Nat.add_mod,ih,Nat.pow_mod,odd,one_pow]
      omega
  rw [sigma_one_apply_prime_pow pr,Nat.dvd_iff_mod_eq_zero,h]
  omega

theorem power_dvd {m : ℕ} (hm : m ≠ 0) :
    2^(m.primeFactors.filter fun p => p ≠ 2 ∧ m.factorization p % 2 = 1).card ∣ sigma 1 m := by
  have S : sigma 1 m = ∏ q ∈ m.primeFactors, sigma 1 (q^m.factorization q) := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm]
    apply prod_congr rfl
    intro q hq
    rw [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hq)]
    simp only [mul_one]
  rw [S,← prod_const]
  apply dvd_trans _ (prod_dvd_prod_of_subset _ _ _ (filter_subset (fun p => p ≠ 2 ∧ m.factorization p % 2 = 1) m.primeFactors))
  apply prod_dvd_prod_of_dvd
  intro i hi
  obtain ⟨pr,ne,od⟩ := mem_filter.mp hi
  exact two_factor (Nat.prime_of_mem_primeFactors pr) ne od


theorem OMA.solution : OMA.R_oeis_a231366_R2.H1 := by
  intro n m d j hn hd hm hj he
  have pos : 0 < m := by omega
  have low := (sigma_limits hn.ne').1
  have eq : 2*sigma 1 m = 2*sigma 1 n + d*(m+n+1) := by
    have := collision_eq hn pos he
    rw [hm] at this ⊢
    nlinarith
  refine ⟨dvd_trans (Nat.pow_dvd_pow 2 (hj.le.trans (min_le_left _ _))) (power_dvd hn.ne'),
    dvd_trans (Nat.pow_dvd_pow 2 (hj.le.trans (min_le_right _ _))) (power_dvd pos.ne'),eq,?_⟩
  have L : (d+1)*(m+n) ≤ 2*sigma 1 m := by nlinarith
  have T : ((d+1)*(m+n))^2 ≤ 4*(if 2 ∣ m then 4*(2*m.primeFactors.card-1) else 2*m.primeFactors.card+1)*m^2 := by
    refine (Nat.pow_le_pow_left L 2).trans ?_
    rw [mul_pow, mul_assoc 4]
    exact Nat.mul_le_mul_left 4 (divisor_bound pos.ne')
  refine ⟨?_,T⟩
  apply Nat.lt_of_mul_lt_mul_right (a := m^2)
  rw [← mul_pow]
  exact lt_of_lt_of_le (Nat.pow_lt_pow_left (Nat.mul_lt_mul_of_pos_left
    (by omega : m < m+n) (by omega : 0 < d+1)) (by decide : 2 ≠ 0)) T
