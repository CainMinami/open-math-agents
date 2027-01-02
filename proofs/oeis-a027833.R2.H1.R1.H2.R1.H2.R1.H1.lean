import OMAReductions.R_oeis_a027833_R2_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# Twin prime gaps in the interval from 601 to 1200

Cover the interval by blocks ending just before a twin prime.
Sieve each block by the primes up to 31 to upper bound its prime count.
-/

private def candidates (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => candidates a k + if (a+k).Coprime 200560490130 then 1 else 0

private lemma upper (a : ℕ) (ha : 31 < a) (k : ℕ) :
    Nat.count Nat.Prime (a+k) ≤ Nat.count Nat.Prime a + candidates a k := by
  induction k with
  | zero => simp [candidates]
  | succ k ih =>
    rw [← Nat.add_assoc, Nat.count_succ, candidates]
    by_cases hs : (a+k).Prime
    · have cop : (a+k).Coprime 200560490130 := by
        rw [show 200560490130 = primorial 31 by decide +kernel,
          hs.coprime_iff_not_dvd, hs.dvd_primorial_iff]
        omega
      simp only [if_pos hs, if_pos cop]
      omega
    · simp only [if_neg hs]
      omega

private lemma lower (p : ℕ) (hp : 600 < p) :
    (20 : ℝ) < Real.log (p + 1 : ℕ) ^ 2 := by
  have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hv : Real.exp 5 < ((p+1:ℕ):ℝ) := by
    calc
      Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      _ < 3^5 := pow_lt_pow_left₀ he (Real.exp_pos _).le (by decide)
      _ < _ := by norm_num; exact_mod_cast (by omega : 243 < p+1)
  have h := (Real.lt_log_iff_exp_lt (by positivity : (0 : ℝ) < (p+1:ℕ))).mpr hv
  nlinarith

private lemma block (a p r : ℕ) (ha : 31 < a) (hp : 600 < p) (lo : a ≤ p)
    (hi : p < r) (test : r.Prime ∧ (r+2).Prime ∧ candidates a (r-a) ≤ 20) :
    ∃ t : ℕ, p < t ∧ t.Prime ∧ (t+2).Prime ∧
      ((Nat.count Nat.Prime t - Nat.count Nat.Prime p : ℕ) : ℝ) < Real.log (p+1:ℕ)^2 := by
  refine ⟨r,hi,test.1,test.2.1,?_⟩
  have u := upper a ha (r-a)
  rw [Nat.add_sub_of_le (by omega : a ≤ r)] at u
  have v := Nat.count_monotone Nat.Prime lo
  apply lt_of_le_of_lt _ (lower p hp)
  have := test.2.2
  exact_mod_cast (by omega : Nat.count Nat.Prime r - Nat.count Nat.Prime p ≤ 20)

set_option maxHeartbeats 700000 in
theorem OMA.solution : OMA.R_oeis_a027833_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro p lo hi _ _
  by_cases h0 : p < 659
  · exact block 601 p 659 (by decide) lo (by omega) h0 (by decide +kernel)
  by_cases h1 : p < 809
  · exact block 659 p 809 (by decide) lo (by omega) h1 (by decide +kernel)
  by_cases h2 : p < 881
  · exact block 809 p 881 (by decide) lo (by omega) h2 (by decide +kernel)
  by_cases h3 : p < 1019
  · exact block 881 p 1019 (by decide) lo (by omega) h3 (by decide +kernel)
  by_cases h4 : p < 1091
  · exact block 1019 p 1091 (by decide) lo (by omega) h4 (by decide +kernel)
  exact block 1091 p 1229 (by decide) lo (by omega) (by omega) (by decide +kernel)
