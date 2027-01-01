import OMAReductions.R_oeis_a230261_R1_H2_R1_H2_R1_H2_R1
namespace OMA.Q230261

-- A balanced trial division tree keeps the reduction depth logarithmic.
def clearRange (n s : ℕ) : ℕ → ℕ → Bool
  | 0, a => n % (a*s+1) != 0
  | k+1, a => n < (a*s+1)^2 || (clearRange n s k a && clearRange n s k (a + 2^k))

lemma clear_correct {n d s : ℕ} (h : d*s+1 ∣ n) (hs : (d*s+1)^2 ≤ n) (k a : ℕ)
    (lo : a ≤ d) (hi : d < a + 2^k) : clearRange n s k a = false := by
  induction k generalizing a with
  | zero =>
    have : a = d := by simp at hi; omega
    simp [clearRange, this, Nat.mod_eq_zero_of_dvd h]
  | succ k ih =>
    have ha : (a*s+1)^2 ≤ n := le_trans (by gcongr) hs
    rw [pow_succ] at hi
    by_cases hc : d < a + 2^k
    · simp [clearRange, not_lt.mpr ha, ih a lo hc]
    · simp [clearRange, not_lt.mpr ha, ih (a+2^k) (by omega) (by omega)]

def test (s k n : ℕ) := 2 ≤ n && n < ((2^k+1)*s+1)^2 && clearRange n s k 1

lemma correct {s k n : ℕ} (h : test s k n = true)
    (form : ∀ p : ℕ, p.Prime → p ∣ n → ∃ d, p = d*s+1) : n.Prime := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra hn
  have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hn
  have hm := Nat.minFac_prime (by omega : n ≠ 1)
  have hd := Nat.minFac_dvd n
  obtain ⟨d, he⟩ := form _ hm hd
  have h2 := hm.two_le
  rw [he] at h2 hs hd
  have lo : 1 ≤ d := by
    by_contra! h0
    have : d = 0 := by omega
    simp [this] at h2
  have hi : d < 1 + 2^k := by
    by_contra! hu
    rw [add_comm] at hu
    exact h.1.2.not_ge ((show ((2^k+1)*s+1)^2 ≤ (d*s+1)^2 by gcongr).trans hs)
  exact Bool.false_ne_true ((clear_correct hd hs k 1 lo hi).symm.trans h.2)

lemma small {n : ℕ} (h : test 1 6 n = true) : n.Prime :=
  correct h fun p hp _ => ⟨p-1, by have := hp.two_le; omega⟩

-- All q are even, so the quartic prime test only needs divisors 8d+1.
def qs : List ℕ := [2,4,6,16,20,24,28,34,46,48,54,56,74,80,82,88,90,106,118,
  132,140,142,154,164,174,194,198,204,210,220,228,242,266,276,320]

set_option maxHeartbeats 4000000 in
lemma table : (qs.all fun q => 0 < q && q % 2 == 0 && test 8 14 (q^4+1)) = true := by decide +kernel

def hit (n q : ℕ) : Bool :=
  let p := 2*n-1-q
  p + q == 2*n-1 && test 1 6 p && test 1 6 (p+6)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma cover : ((List.range 303).all fun i => qs.any (hit (304+i))) = true := by decide +kernel
end OMA.Q230261
open OMA.Q230261 in
theorem OMA.solution : OMA.R_oeis_a230261_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn hu _
  have hx := List.all_eq_true.mp cover (n-304) (List.mem_range.mpr (by omega))
  rw [show 304+(n-304) = n by omega] at hx
  obtain ⟨q,hq,h⟩ := List.any_eq_true.mp hx
  have ht := List.all_eq_true.mp table q hq
  simp only [hit, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h ht
  refine ⟨_, q, ht.1.1, small h.1.2, small h.2, correct ht.2 ?_, h.1.1⟩
  intro p hp hd
  have hq2 := Nat.even_iff.mpr ht.1.2
  exact Nat.pow_pow_add_primeFactors_one_lt (n := 2) (a := q) hp
    ((hq2.pow_of_ne_zero (by decide : 4 ≠ 0)).add_one.ne_two_of_dvd_nat hd) hd
