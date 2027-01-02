import OMAReductions.R_mo_183108_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Credit: @huurou
-- Source: https://mathoverflow.net/questions/183108
-- Related numerical search: https://mathoverflow.net/a/247980 (WhatsUp)
-- The recurrence and its correctness proof are adapted from @Aranduil.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/417627

namespace BinomialWindow2424

-- C(4, 2) = 6から始め、各項の剰余を確認しながら次の項を求める。
def scan : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, n, c =>
    let p := 2*n*(n-1)+1
    decide (c % p ≠ 2 % p) && scan k (n+1) (2*(2*n+1)*c/(n+1))

-- 中央二項係数の漸化式から割り算が常に正確であることと、区間全体の不一致を示す。
theorem scan_sound (k n : ℕ) (h : scan k n (Nat.centralBinom n) = true) :
    ∀ j : ℕ, n ≤ j → j < n+k →
      ¬ (Nat.choose (2*j) j ≡ 2 [MOD 2*j*(j-1)+1]) := by
  induction k generalizing n with
  | zero =>
    intro j hl hu
    omega
  | succ k ih =>
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq,
      ← Nat.succ_mul_centralBinom_succ, Nat.mul_div_cancel_left _ (Nat.succ_pos n)] at h
    intro j hl hu
    rcases eq_or_lt_of_le hl with e | e
    · subst j
      exact h.1
    · exact ih (n+1) h.2 j e (by omega)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checked : scan 2423 2 6 = true := by decide +kernel

end BinomialWindow2424

theorem OMA.solution : OMA.R_mo_183108_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn hu _ _
  exact BinomialWindow2424.scan_sound 2423 2 BinomialWindow2424.checked n (by omega) (by omega)
