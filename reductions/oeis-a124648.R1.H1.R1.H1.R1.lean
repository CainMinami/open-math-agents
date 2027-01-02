import OMAReductions.R_oeis_a124648_R1_H1_R1

open Finset OMA.R_oeis_a124648_R1

namespace OMA.R_oeis_a124648_R1_H1_R1_H1_R1


private lemma weight (x : ℤ) (k : ℕ) :
    (∏ i : Fin 5, x^(2*k*(i.val+2))) = (x^40)^k := by
  rw [prod_pow_eq_pow_sum,← pow_mul,← Finset.mul_sum]
  have : (∑ i : Fin 5, (i.val + 2)) = 20 := by decide
  rw [this,show 2*k*20 = 40*k by ring]

private lemma margin (k : ℕ) (hk : 22 ≤ k) :
    4 * (100 * (81:ℤ)^k * (9^40)^k + 31 * (15*10^39)^k) < 2^k * (10^40)^k := by
  have main : (81:ℤ)^k * (9^40)^k ≤ (15*10^39)^k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have gain : 524 * (15*10^39 : ℤ)^k < 2^k * (10^40)^k := by
    rw [← mul_pow]
    clear main
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k _ ih =>
      rw [pow_succ, pow_succ ((2:ℤ)*10^40),← mul_assoc]
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_right ih (by norm_num))
        (mul_le_mul_of_nonneg_left (by norm_num) (by positivity))
  linarith only [main,gain]

def H1 : Prop :=
  ∀ k : ℕ, ((Ico (100^k) (100^(k+1))).filter
    (fun n => 0 ∉ Nat.digits 10 n)).card ≤ 100 * 81^k

/-- Centered correlations control the number of joint successes.
The constant 31 is the number of nonempty subsets of the five tests. -/
def H2 : Prop :=
  ∀ (A : Finset ℕ) (w : ℕ → Fin 5 → ℤ) (b : Fin 5 → ℤ) (P : ℤ),
    (∀ s : Finset (Fin 5), s.Nonempty →
      (∑ n ∈ A, (∏ i ∈ s, (w n i - b i)) * ∏ i ∈ univ \ s, b i) ≤ P) →
    (∑ n ∈ A, ∏ i, w n i) ≤ A.card * (∏ i, b i) + 31*P

/-- It suffices to bound 31 signed correlations. The empty subset contributes
only 100 times (100 * (9/10)^42)^k after normalization. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    let A := ((Ico (100^k) (100^(k+1))).filter
      (fun n => 0 ∉ Nat.digits 10 n)).filter fun n => n%100 ∈ ({12,14,16,18,24,26,32,36,38,42,44,46,54,56,58,62,64,66,68,74,76,82,86,88,92,94,96} : Finset ℕ)
    let w := fun (n : ℕ) (i : Fin 5) =>
      if 0 ∉ Nat.digits 10 (n^(i.val+2)) then (10 : ℤ)^(2*k*(i.val+2)) else 0
    let b := fun (i : Fin 5) => (9 : ℤ)^(2*k*(i.val+2))
    ∀ s : Finset (Fin 5), s.Nonempty →
      (∑ n ∈ A, (∏ i ∈ s, (w n i - b i)) * ∏ i ∈ univ \ s, b i) ≤ (15*10^39)^k

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a124648_R1_H1_R1.H1 := by
  rintro size expand ⟨K,h⟩
  refine ⟨max 22 K,fun k hk => ?_⟩
  let A := ((Ico (100^k) (100^(k+1))).filter
      (fun n => 0 ∉ Nat.digits 10 n)).filter fun n => n%100 ∈ ({12,14,16,18,24,26,32,36,38,42,44,46,54,56,58,62,64,66,68,74,76,82,86,88,92,94,96} : Finset ℕ)
  let B := ((Ico (100^k) (100^(k+1))).filter
      (fun n => ∀ i : Fin 6, 0 ∉ Nat.digits 10 (n^(i.val+1)))).filter
      fun n => n%100 ∈ ({12,14,16,18,24,26,32,36,38,42,44,46,54,56,58,62,64,66,68,74,76,82,86,88,92,94,96} : Finset ℕ)
  let w := fun (n : ℕ) (i : Fin 5) =>
      if 0 ∉ Nat.digits 10 (n^(i.val+2)) then (10 : ℤ)^(2*k*(i.val+2)) else 0
  let b := fun (i : Fin 5) => (9 : ℤ)^(2*k*(i.val+2))
  change 4*B.card < 2^k
  have sub : B ⊆ A := by
    intro n hn
    unfold B at hn
    obtain ⟨hn,he⟩ := mem_filter.mp hn
    obtain ⟨hi,hp⟩ := mem_filter.mp hn
    have h1 : 0 ∉ Nat.digits 10 n := by simpa using hp 0
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hi,h1⟩,he⟩
  have cap : (A.card : ℤ) ≤ 100*81^k := by
    have small : A.card ≤ 100*81^k := (card_filter_le _ _).trans (size k)
    exact_mod_cast small
  have lo : (B.card : ℤ) * (10^40)^k ≤ ∑ n ∈ A, ∏ i, w n i := by
    calc
      _ = ∑ _n ∈ B, ((10:ℤ)^40)^k := by simp
      _ = ∑ n ∈ B, ∏ i, w n i := by
        refine sum_congr rfl fun n hn => ?_
        unfold B at hn
        obtain ⟨hi,_⟩ := mem_filter.mp hn
        have hp := (mem_filter.mp hi).2
        rw [← weight]
        refine prod_congr rfl fun i _ => ?_
        have h1 : 0 ∉ Nat.digits 10 (n^(i.val+2)) := hp ⟨i.val+1,by omega⟩
        exact (if_pos h1).symm
      _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg sub fun n _ _ => prod_nonneg fun i _ => ?_
        unfold w
        split <;> positivity
  have hi := expand A w b ((15*10^39)^k) (h k (le_max_right _ _ |>.trans hk))
  have val : (∏ i, b i) = ((9:ℤ)^40)^k := weight 9 k
  rw [val] at hi
  have htot := (lo.trans hi).trans
    (add_le_add (mul_le_mul_of_nonneg_right cap (by positivity : (0:ℤ) ≤ (9^40)^k)) le_rfl)
  have hlt := lt_of_le_of_lt (mul_le_mul_of_nonneg_left htot (by norm_num : (0:ℤ) ≤ 4))
    (margin k ((le_max_left _ _).trans hk))
  rw [← mul_assoc] at hlt
  have hx : 4 * (B.card : ℤ) < 2^k :=
    lt_of_mul_lt_mul_right hlt (by positivity)
  exact_mod_cast hx

end OMA.R_oeis_a124648_R1_H1_R1_H1_R1

