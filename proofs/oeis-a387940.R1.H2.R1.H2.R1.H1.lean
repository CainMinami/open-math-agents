import OMAReductions.R_oeis_a387940_R1_H2_R1_H2_R1
import Mathlib

/-! The range `2348 < n ≤ 20000` with `¬ 3 ∣ n`: a prime `p ≤ 181` with `p ≡ 2n (mod 3)` and
`2*n+p` prime always exists. Primality of `2*n+p ≤ 201^2` is certified by `gcd(2*n+p, 201!) = 1`. -/

namespace OMA.P_oeis_a387940_R1_H2_R1_H2_R1_H1

private def F : ℕ := 158520231340322891214025006000369197521322331515121825922243249182116249442644071926981161086408909404739619639922847404881786200838770058117447251615518816153806034311423426764716794777728411569911784512291060691664690376713087265508782372723922354551304572738521493300705432412738235136532691872618031963366780714364483372318720000000000000000000000000000000000000000000000000

private theorem F_eq : Nat.factorial 201 = F := by decide +kernel

private theorem prime_of_gcd {q : ℕ} (hlo : 201 < q) (hhi : q ≤ 201^2)
    (hg : Nat.gcd q F = 1) : q.Prime := by
  by_contra hq
  have hm := Nat.minFac_prime (show q ≠ 1 by omega)
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < q) hq
  have hle : q.minFac ≤ 201 := by
    by_contra h
    rw [not_le] at h
    nlinarith
  have hd : q.minFac ∣ Nat.gcd q F :=
    Nat.dvd_gcd (Nat.minFac_dvd q) (F_eq ▸ Nat.dvd_factorial hm.pos hle)
  rw [hg] at hd
  exact hm.one_lt.ne' (Nat.dvd_one.mp hd)

private def L : List ℕ :=
  [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181]

private theorem L_prime : ∀ p ∈ L, p.Prime ∧ p ≤ 181 := by decide +kernel

private def chk (n : ℕ) : Bool :=
  n % 3 == 0 || L.any fun p => p % 3 == (2*n) % 3 && Nat.gcd (2*n+p) F == 1

private def sweep : ℕ → ℕ → Bool
  | 0, _ => true
  | f+1, k => chk k && sweep f (k+1)

private theorem sweep_ok : ∀ f k, sweep f k = true → ∀ j, k ≤ j → j < k+f → chk j = true := by
  intro f
  induction f with
  | zero => intro k _ j h1 h2; omega
  | succ f ih =>
    intro k h j h1 h2
    simp only [sweep, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · exact e ▸ h.1
    · exact ih (k+1) h.2 j (by omega) (by omega)

set_option maxRecDepth 100000 in
private theorem checked : sweep 17652 2349 = true := by decide +kernel

end OMA.P_oeis_a387940_R1_H2_R1_H2_R1_H1

open OMA.P_oeis_a387940_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a387940_R1_H2_R1_H2_R1.H1 := by
  intro n hn hle h3 _ _
  have hc := sweep_ok 17652 2349 checked n (by omega) (by omega)
  have h0 : (n % 3 == 0) = false := by simp; omega
  simp only [chk, h0, Bool.false_or] at hc
  obtain ⟨p, hpL, hg⟩ := List.any_eq_true.mp hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hg
  obtain ⟨hpp, hp⟩ := L_prime p hpL
  exact ⟨p, hg.1, hpp, prime_of_gcd (by omega) (by norm_num; omega) hg.2⟩
