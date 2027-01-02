import OMAReductions.R_oeis_a144104_R1_H2_R1

/-!
Invert the gap statistic. If the adjusted gap sets a record then so
does the ordinary gap. A record of size d starts at the first block
of d-1 successive composite integers, shifted back by one. A lower
bound for this first occurrence suffices, with small gaps covered
by a finite prime chain and an elementary logarithmic comparison.
-/
namespace OMA.R_oeis_a144104_R1_H2_R1_H2_R1

open Real OMA.S_oeis_a144104 OMA.R_oeis_a144104_R1_H2_R1

private lemma large_log (p : ℕ) (h : 131072 ≤ p) : 125 ≤ (log p)^2 - log p - 2 := by
  have hl : 17 * (69314718/100000000:ℝ) ≤ log p := by
    calc
      _ ≤ (17:ℕ)*log 2 := by push_cast; linarith [Real.log_two_gt_d9]
      _ = log ((2:ℝ)^17) := (Real.log_pow _ _).symm
      _ ≤ log p := log_le_log (by positivity) (by norm_num; exact_mod_cast h)
  nlinarith

private lemma cost {x y : ℝ} (hx : 2048 ≤ x) (hy : 0 < y)
    (gap : y-x ≤ (log x)^2-log x-2) :
    x * (log y-log x) ≤ (log x)^2-log x-1-(383/100)/log x := by
  have h := log_ge_seven hx
  have ht := log_tangent hy (show 0 < x by linarith)
  have : (383/100)/log x ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  linarith

def H1 : Prop :=
  ∀ p : ℕ, 2521 ≤ p → p < 131072 →
    ∃ q : ℕ, q.Prime ∧ p < q ∧ (q:ℝ) - p ≤ (log p)^2 - log p - 2

def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (∀ i : ℕ, 1 ≤ i → i < n → prime (i+1)-prime i < prime (n+1)-prime n) →
    IsLeast {x : ℕ | 2 ≤ x ∧ ∀ j : ℕ, 0 < j → j < prime (n+1)-prime n → ¬ (x+j).Prime}
      (prime n)

def H3 : Prop :=
  ∀ d : ℕ, 126 ≤ d → Even d →
    exp ((1 + √(4*(d:ℝ)+9))/2) ≤
      (sInf {x : ℕ | 2 ≤ x ∧ ∀ j : ℕ, 0 < j → j < d → ¬ (x+j).Prime} : ℕ)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a144104_R1_H2_R1.H2 := by
  intro cert first lower
  unfold OMA.R_oeis_a144104_R1_H2_R1.H2
  intro L D R n hn big _ record
  have hp := later_start hn big
  have hpr : (2048:ℝ) ≤ prime n := by exact_mod_cast (by omega : 2048 ≤ prime n)
  apply cost hpr (by exact_mod_cast (isprime (n+1)).pos)
  by_cases small : prime n < 131072
  · obtain ⟨q,hq,lt,le⟩ := cert _ hp small
    have hv : (prime (n+1):ℝ) ≤ q := by exact_mod_cast next_le hn hq lt
    linarith
  have pn := prime_lt hn (Nat.lt_succ_self n)
  rw [← Nat.cast_sub pn.le]
  by_cases short : D n ≤ 125
  · exact (show (D n:ℝ) ≤ 125 by exact_mod_cast short).trans (large_log _ (by omega))
  have earlier (i : ℕ) (hi : 1 ≤ i) (lt : i < n) : D i < D n := by
    by_cases b : 44 < D i
    · have li : (7:ℝ) ≤ L i := log_ge_seven (by
        exact_mod_cast (by have := later_start hi b; omega : 2048 ≤ prime i))
      have inc : L i ≤ L n := log_le_log (by exact_mod_cast (isprime i).pos)
        (by exact_mod_cast prime_mono lt.le)
      have hh := record i hi lt b
      change (D i:ℝ)-(L i^2-3*L i) < (D n:ℝ)-(L n^2-3*L n) at hh
      have h : (D i:ℝ) < D n := by
        nlinarith [mul_nonneg (sub_nonneg.mpr inc) (show 0 ≤ L n+L i-3 by linarith)]
      exact_mod_cast h
    · omega
  have least := first n hn earlier
  have ev : Even (D n) := by
    obtain ⟨u,hu⟩ := (isprime n).odd_of_ne_two (by omega)
    obtain ⟨v,hv⟩ := (isprime (n+1)).odd_of_ne_two
      (ne_of_gt (lt_trans (show 2 < prime n by omega) pn))
    exact ⟨v-u,by unfold D; omega⟩
  have hi := lower (D n) (by omega) ev
  unfold D at hi
  rw [least.csInf_eq] at hi
  change exp ((1+√(4*(D n:ℝ)+9))/2) ≤ (prime n:ℝ) at hi
  have lg := (Real.le_log_iff_exp_le (by exact_mod_cast (isprime n).pos : (0:ℝ)<prime n)).mpr hi
  have sq := Real.sq_sqrt (show 0 ≤ 4*(D n:ℝ)+9 by positivity)
  change (D n:ℝ) ≤ (log (prime n))^2-log (prime n)-2
  have pos := Real.sqrt_nonneg (4*(D n:ℝ)+9)
  nlinarith [sq_le_sq₀ pos (show 0 ≤ 2*log (prime n)-1 by linarith) |>.mpr
    (by linarith : √(4*(D n:ℝ)+9) ≤ 2*log (prime n)-1)]

end OMA.R_oeis_a144104_R1_H2_R1_H2_R1
