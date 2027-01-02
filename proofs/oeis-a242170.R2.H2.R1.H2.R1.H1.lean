import OMAReductions.R_oeis_a242170_R2_H2_R1_H2_R1

-- Credit: @sashaMSU
open OMA.S_oeis_a242170 OMA.R_oeis_a242170_R2 Finset

namespace TrinomialScan

/- At index i the state consists of T i, T (i+1), and the product
through T (i+1). The gcd may count repeated prime factors, which
only strengthens the bound being checked. -/
private def scan : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | t+1, i, a, b, P =>
    let c := ((2*i+3)*b + 3*(i+1)*a) / (i+2)
    let g := Nat.gcd c P
    (decide (i+2 ≤ 302) || (decide (0 < g) && decide (g^2 ≤ 2^(i+2)))) &&
      scan t (i+1) b c (P*c)

private def prior (i : ℕ) := ∏ k ∈ range i, centralTrinomial k

private theorem sound (t i : ℕ)
    (h : scan t i (centralTrinomial i) (centralTrinomial (i+1)) (prior (i+2)) = true)
    (n : ℕ) (lo : 302 < n) (a : i+2 ≤ n) (b : n < i+2+t) :
    let g := Nat.gcd (centralTrinomial n) (prior n)
    0 < g ∧ g^2 ≤ 2^n := by
  induction t generalizing i with
  | zero => omega
  | succ t ih =>
    have step : prior (i+3) = prior (i+2) * centralTrinomial (i+2) :=
      prod_range_succ _ _
    simp only [scan, ← rec_nat i, Nat.mul_div_cancel_left _ (show 0 < i+2 by omega),
      ← step, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases a.eq_or_lt with rfl | lt
    · exact h.1.resolve_left (by omega)
    · exact ih (i+1) h.2 (by omega) (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem checked : scan 603 0 1 1 1 = true := by decide +kernel

private theorem bound (n : ℕ) (lo : 302 < n) (hi : n ≤ 604) :
    let g := Nat.gcd (centralTrinomial n) (prior n)
    0 < g ∧ g^2 ≤ 2^n := by
  apply sound 603 0 _ n lo (by omega) (by omega)
  simpa [prior, prod_range_succ, centralTrinomial] using checked

end TrinomialScan

open TrinomialScan

theorem OMA.solution : OMA.R_oeis_a242170_R2_H2_R1_H2_R1.H1 := by
  intro n lo hi D h0 h1 hr d hd hc h
  have div : d ∣ Nat.gcd (centralTrinomial n) (prior n) := by
    apply squarefree_transfer hd
    intro p hp hpd
    have big : 2*n < p := by
      by_contra! hle
      exact hp.ne_one ((hc.of_dvd_left hpd).eq_one_of_dvd (hp.dvd_factorial.mpr hle))
    obtain ⟨hn,k,_,hk,hpk⟩ :=
      (collision_iff (by omega : 2 < n) hp big h0 h1 hr).mpr (hpd.trans h)
    exact Nat.dvd_gcd hn (hpk.trans (dvd_prod_of_mem _ (mem_range.mpr hk)))
  obtain ⟨pos,small⟩ := bound n lo hi
  exact le_trans (Nat.pow_le_pow_left (Nat.le_of_dvd pos div) 2) small

