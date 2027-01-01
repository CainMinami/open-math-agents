import OMAReductions.R_oeis_a127208_R2_H1_R1_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a127208 (lucas)
open NoePostLucasReduction
open Finset

private lemma lpos (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) : 0 < lucas n k := by
  rcases hk.eq_or_lt with h|h
  · rw [← h,lucas_one (by omega)]
    decide
  have hh := strict_index hn le_rfl h
  rw [lucas_one (by omega)] at hh
  omega

/-- Once the orders separate, the difference itself increases.
At the later order's first exceptional step the difference has
already grown enough to absorb its initial value at zero. -/
private lemma order_gap (n m k : ℕ) (hn : 2 ≤ n) (hm : n < m) (hk : n < k) :
    let D := fun i => lucas m i - lucas n i
    (k:ℤ) ≤ D k ∧ ∀ i, 1 ≤ i → i < k → D i < D k := by
  let D := fun i => lucas m i - lucas n i
  change (k:ℤ) ≤ D k ∧ ∀ i, 1 ≤ i → i < k → D i < D k
  change n+1 ≤ k at hk
  induction k, hk using Nat.le_induction with
  | base =>
    have he : D (n+1) = (n:ℤ)+1 := by
      unfold D
      rw [prefix_eq (by omega) (show n+1 ≤ m from hm), late hn le_rfl,Nat.sub_self,lucas_zero,
        prefix_eq (by omega : 1 ≤ n) le_rfl, pow_succ]
      ring
    rw [he]
    refine ⟨by omega,?_⟩
    intro i hi hin
    unfold D
    rw [prefix_eq hi (by omega : i ≤ m),prefix_eq hi (by omega : i ≤ n)]
    omega
  | succ k hk ih =>
    have hs : D k < D (k+1) := by
      have hp := lpos n (k-n) hn (by omega)
      have hlow := ih.1
      by_cases ht : k < m
      · unfold D at hlow ⊢
        rw [early (by omega) ht,late hn (by omega)]
        omega
      have he := late (show 2 ≤ m by omega) (show m ≤ k by omega)
      by_cases h : k = m
      · rw [show k-m=0 by omega,lucas_zero] at he
        unfold D at hlow ⊢
        rw [he,late hn (by omega)]
        omega
      have ho := ih.2 (k-m) (by omega) (by omega)
      have hl := strict_index hn (show 1 ≤ k-m by omega) (show k-m < k-n by omega)
      unfold D at ho ⊢
      rw [he,late hn (by omega)]
      omega
    refine ⟨by have := ih.1; omega,?_⟩
    intro i hi hik
    rcases (show i = k ∨ i < k by omega) with rfl|hit
    · exact hs
    exact (ih.2 i hi hit).trans hs

private lemma upper (n k : ℕ) (hn : 2 ≤ n) (hk : n < k) : lucas n k < 2^k-1 := by
  have h : (k:ℤ) ≤ lucas k k - lucas n k := (order_gap n k k hn hk hk).1
  rw [prefix_eq (by omega : 1 ≤ k) le_rfl] at h
  omega

private lemma loss (n k : ℕ) (hn : 2 ≤ n) (hk : n < k) :
    2^(n+1)*((2:ℤ)^k-1-lucas n k) ≤ k*(2:ℤ)^k := by
  change n+1 ≤ k at hk
  induction k, hk using Nat.le_induction with
  | base =>
    rw [late hn le_rfl,Nat.sub_self,lucas_zero,prefix_eq (by omega : 1 ≤ n) le_rfl,pow_succ]
    push_cast
    exact le_of_eq (by ring)
  | succ k hk ih =>
    have hb : 1 + lucas n (k-n) ≤ 2^(k-n) := by
      by_cases ht : k-n ≤ n
      · rw [prefix_eq (by omega) ht]
        omega
      have := upper n (k-n) hn (by omega)
      omega
    have hc := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (2:ℤ)^(n+1))
    rw [← pow_add,show n+1+(k-n)=k+1 by omega, pow_succ _ k] at hc
    rw [late hn (by omega),pow_succ _ k]
    push_cast
    linarith only [ih,hc]

theorem OMA.solution : OMA.R_oeis_a127208_R2_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro n m k j hn hm hk hj he
  have ho : lucas n k < lucas m k := by
    have h : (k:ℤ) ≤ lucas m k - lucas n k := (order_gap n m k hn hm hk).1
    omega
  have hjk : j < k := by
    by_contra! bad
    rcases bad.eq_or_lt with h|h
    · subst j; omega
    have := strict_index (by omega : 2 ≤ m) (by omega : 1 ≤ k) h
    omega
  refine ⟨hjk,?_⟩
  by_contra! h
  have hl := loss n k hn hk
  have ht : (k:ℤ) ≤ 2^n := by exact_mod_cast h
  have hr := hl.trans (mul_le_mul_of_nonneg_right ht (by positivity))
  rw [pow_succ _ n,mul_assoc] at hr
  have hc := le_of_mul_le_mul_left hr (by positivity : 0 < (2:ℤ)^n)
  have hu := upper m j (by omega) hj
  have hp : (2:ℤ)^(j+1) ≤ 2^k := pow_le_pow_right₀ (by norm_num) hjk
  rw [pow_succ] at hp
  omega
