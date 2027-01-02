import OMAReductions.R_oeis_a277439_R1_H2_R1_H2_R1
import Mathlib

/-!
# Dyadic loss and an integer test for A277439

We continue @bing2572770813-cell's near-factor reduction, using its
valuation recurrence and localization lemmas based on @cheniverse
(PR 196625). The private arguments needed below are reproduced and
extended in this reduction and in the proof of H1.

When a valuation descends by quotient q, a displacement from a multiple
of p is scaled by q with an error of at most one. Only quotient two
can maintain the full radius indefinitely. H1 keeps the product r of
all the larger quotients, giving the bound 2p + (r+1)q ≤ 2K+4
with K = 2^a r q adjacent to k. Every odd divisor t of K divides rq.
Consequently t+q+2p ≤ 2K+4 holds simultaneously for all such t.
For example, in the square case k=p, taking t=q forces q=3 and
K=p+1. No odd divisor of K can then exceed three.

Both neighbors of n are odd. Their proper divisors are at most
(n+1)/3, so H2 permits an integer recurrence confined to this shorter
interval. H3 is the remaining problem of finding a prime with unequal
total contributions to the two sides of the valuation equation.
It uses just the two candidate neighbors kp and m. The global
conditions on factors of the two neighbors are no longer needed.
-/

namespace OMA.R_oeis_a277439_R1_H2_R1_H2_R1_H2_R1

open Finset OMA.S_oeis_a277439

theorem c_one : c 1 = 1 := by rw [c]; norm_num

private theorem product_eq (n m : ℕ) (hn : 2 ≤ n) (hm : 0 < m) (hle : m ≤ n+1) :
    ∏ i ∈ Icc 1 (n-1), (if m / (i+1) < n then if i+1 ∣ m then c (m / (i+1)) else 1 else 1) = ∏ d ∈ m.properDivisors, c d := by
  have active {i : ℕ} (h : (if m / (i+1) < n then if i+1 ∣ m then c (m / (i+1)) else 1 else 1) ≠ 1) : m / (i+1) < n ∧ i+1 ∣ m := by
    by_contra! h'
    split at h <;> simp_all
  have val {i : ℕ} (h : (if m / (i+1) < n then if i+1 ∣ m then c (m / (i+1)) else 1 else 1) ≠ 1) : (if m / (i+1) < n then if i+1 ∣ m then c (m / (i+1)) else 1 else 1) = c (m / (i+1)) := by
    simp [(active h).1, (active h).2]
  have factor {i : ℕ} (h : (if m / (i+1) < n then if i+1 ∣ m then c (m / (i+1)) else 1 else 1) ≠ 1) : m / (i+1) * (i+1) = m :=
    Nat.div_mul_cancel (active h).2
  apply prod_bij_ne_one (fun i _ _ => m / (i+1))
  · intro i hi h
    have hi' := (mem_Icc.mp hi).1
    exact (Nat.mem_properDivisors_iff_exists (by omega : m ≠ 0)).2
      ⟨i+1, by omega, (factor h).symm⟩
  · intro i hi h j hj h' heq
    have hpos : 0 < m / (i+1) := by
      apply Nat.pos_of_ne_zero
      intro h0
      have e := factor h
      rw [h0, zero_mul] at e
      omega
    have same : m / (i+1) * (i+1) = m / (i+1) * (j+1) := by
      calc
        _ = m := factor h
        _ = m / (j+1) * (j+1) := (factor h').symm
        _ = _ := by rw [heq]
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hpos same)
  · intro d hd hv
    obtain ⟨q, hq, hmul⟩ := (Nat.mem_properDivisors_iff_exists (by omega : m ≠ 0)).1 hd
    have hdpos := Nat.pos_of_mem_properDivisors hd
    have hd2 : 2 ≤ d := by
      by_contra! h
      exact hv (by simpa [show d = 1 by omega] using c_one)
    have hdn : d < n := by have := Nat.mul_le_mul_left d (show 2 ≤ q by omega); omega
    have hqn : q ≤ n := by have := Nat.mul_le_mul_right q hd2; omega
    have hq' : q-1+1=q := by omega
    have hdiv : m / q = d := by rw [hmul, Nat.mul_div_cancel _ (by omega)]
    have hterm : (if m / ((q-1)+1) < n then if (q-1)+1 ∣ m then c (m / ((q-1)+1)) else 1 else 1) = c d := by
      have hqm : q ∣ m := ⟨d, by simpa [Nat.mul_comm] using hmul⟩
      simp [hq', hdiv, hdn, hqm]
    exact ⟨q-1, mem_Icc.mpr ⟨by omega, by omega⟩, hterm ▸ hv, by simpa [hq'] using hdiv⟩
  · intro i _ h
    exact val h

private theorem recurrence {n : ℕ} (hn : 2 ≤ n) :
    c n = (n : ℚ) / (∏ d ∈ (n+1).properDivisors, c d) /
      (∏ d ∈ (n-1).properDivisors, c d) := by
  conv_lhs => rw [c]
  change (n : ℚ) / (∏ i ∈ Icc 1 (n-1), (if (n+1) / (i+1) < n then if i+1 ∣ (n+1) then c ((n+1) / (i+1)) else 1 else 1)) /
    (∏ i ∈ Icc 1 (n-1), (if (n-1) / (i+1) < n then if i+1 ∣ (n-1) then c ((n-1) / (i+1)) else 1 else 1)) = _
  rw [product_eq n (n+1) hn (by omega) (by omega), product_eq n (n-1) hn (by omega) (by omega)]

theorem child_lt {n m d : ℕ} (hn : 2 ≤ n) (hm : m ≤ n+1)
    (hd : d ∈ m.properDivisors) : d < n := by
  have hpos := Nat.one_lt_of_mem_properDivisors hd
  obtain ⟨q,hq,e⟩ := (Nat.mem_properDivisors_iff_exists (by omega : m ≠ 0)).1 hd
  have := Nat.mul_le_mul_left d (show 2 ≤ q by omega)
  omega

private theorem c_pos (n : ℕ) (hn : 0 < n) : 0 < c n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · simp [h1, c_one]
    · have hn2 : 2 ≤ n := by omega
      have each (m : ℕ) (hm : m ≤ n+1) : 0 < ∏ d ∈ m.properDivisors, c d :=
        Finset.prod_pos (fun d hd => ih d (child_lt hn2 hm hd) (Nat.pos_of_mem_properDivisors hd))
      rw [recurrence hn2]
      exact div_pos (div_pos (by positivity) (each _ (by omega))) (each _ (by omega))

private theorem val_prod (p : ℕ) [Fact p.Prime] (s : Finset ℕ)
    (hs : ∀ d ∈ s, 0 < d) : padicValRat p (∏ d ∈ s, c d) = ∑ d ∈ s, padicValRat p (c d) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [padicValRat.one]
  | insert d s hd ih =>
    have hs' : ∀ j ∈ s, 0 < j := fun j hj => hs j (mem_insert_of_mem hj)
    rw [prod_insert hd, sum_insert hd, padicValRat.mul (c_pos d (hs d (mem_insert_self _ _))).ne']
    · rw [ih hs']
    · exact (Finset.prod_pos (fun j hj => c_pos j (hs' j hj))).ne'

theorem val_recurrence (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 2 ≤ n) :
    padicValRat p (c n) = (padicValNat p n : ℤ) - (∑ d ∈ (n+1).properDivisors, padicValRat p (c d)) - (∑ d ∈ (n-1).properDivisors, padicValRat p (c d)) := by
  have pos (m : ℕ) : 0 < ∏ d ∈ m.properDivisors, c d :=
    Finset.prod_pos (fun d hd => c_pos d (Nat.pos_of_mem_properDivisors hd))
  rw [recurrence hn, padicValRat.div (div_pos (by positivity) (pos _)).ne' (pos _).ne',
    padicValRat.div (by positivity) (pos _).ne', padicValRat.of_nat,
    val_prod p _ (fun _ hd => Nat.pos_of_mem_properDivisors hd),
    val_prod p _ (fun _ hd => Nat.pos_of_mem_properDivisors hd)]

def H1 : Prop := ∀ (n k p : ℕ), 1 < k → p.Prime →
    (n = k*p+1 ∨ n+1 = k*p) → k+2 < 2*p → Odd k → c n = (n:ℚ) →
    ∃ m K q : ℕ, m + k*p = 2*n ∧ (K+1 = k ∨ k+1 = K) ∧
      3 ≤ q ∧ q ∣ m ∧ q ∣ K ∧ Odd q ∧
      ∀ t : ℕ, Odd t → t ∣ K → t+q+2*p ≤ 2*K+4

def H2 : Prop :=
  ∀ n : ℕ, 2 < n → Even n → c n = (n:ℚ) →
    ∀ (t : ℕ) (w : ℕ → ℤ), t.Prime → w 1 = 0 →
    (∀ j : ℕ, 2 ≤ j → 3*j ≤ n+1 →
      w j = (padicValNat t j : ℤ) -
        (∑ d ∈ (j+1).properDivisors, w d) - ∑ d ∈ (j-1).properDivisors, w d) →
    (∑ d ∈ (n+1).properDivisors, w d) + (∑ d ∈ (n-1).properDivisors, w d) = 0

def H3 : Prop :=
  ∀ k p m K q : ℕ, p.Prime → Odd k → p ≤ k → k+2 < 2*p →
    (m = k*p+2 ∨ m+2 = k*p) →
    (K+1 = k ∨ k+1 = K) → 3 ≤ q → q ∣ m → q ∣ K → Odd q →
    (∀ t : ℕ, Odd t → t ∣ K → t+q+2*p ≤ 2*K+4) →
    ∃ (t : ℕ) (w : ℕ → ℤ), t.Prime ∧ w 1 = 0 ∧
    (∀ j : ℕ, 2 ≤ j → 6*j ≤ m+k*p+2 →
      w j = (padicValNat t j : ℤ) -
        (∑ d ∈ (j+1).properDivisors, w d) - ∑ d ∈ (j-1).properDivisors, w d) ∧
    (∑ d ∈ m.properDivisors, w d) + (∑ d ∈ (k*p).properDivisors, w d) ≠ 0

theorem main : H1 → H2 → H3 → OMA.R_oeis_a277439_R1_H2_R1_H2_R1.H2 := by
  intro sharp test search n hn _ hit collide he
  obtain ⟨k,p,hk,pr,near,budget⟩ := hit
  obtain ⟨_,_,_,_,ok,_⟩ := collide k p hk pr near budget
  have en : Even n := by
    have := Nat.odd_iff.mp (ok.mul (pr.odd_iff.mpr (by omega)))
    rw [Nat.even_iff]
    omega
  obtain ⟨m,K,q,eq,adj,hq,dvd,qk,oq,bound⟩ := sharp n k p hk pr near budget ok he
  have pk : p ≤ k := by
    have := bound q oq qk
    omega
  have shift : m = k*p+2 ∨ m+2 = k*p := by omega
  obtain ⟨t,w,pt,base,recw,ne⟩ := search k p m K q pr ok pk budget shift adj hq dvd qk oq bound
  have h := test n (by omega) en he t w pt base (fun j l u => recw j l (by omega))
  apply ne
  rcases near with e|e
  · rw [show m = n+1 by omega,show k*p = n-1 by omega]
    exact h
  rw [show m = n-1 by omega,show k*p = n+1 by omega,add_comm]
  exact h

end OMA.R_oeis_a277439_R1_H2_R1_H2_R1_H2_R1

