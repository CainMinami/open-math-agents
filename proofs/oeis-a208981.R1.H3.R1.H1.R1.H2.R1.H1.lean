import OMAReductions.R_oeis_a208981_R1_H3_R1_H1_R1_H2_R1

/-! A uniform bound for all starting values up to 600.
Check each orbit until it enters the forward invariant set {0,1,2,4}. -/
namespace SmallOrbits
open OMA.S_oeis_a208981

def safe : ℕ → ℕ → Bool
  | 0, n => decide (n ≤ 2 ∨ n = 4)
  | r+1, n => if n ≤ 2 then true else decide (n ≤ 39364) && safe r (collatz n)

theorem trapped (n : ℕ) (h : n ≤ 2 ∨ n = 4) (k : ℕ) :
    collatz^[k] n ≤ 2 ∨ collatz^[k] n = 4 := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    generalize collatz^[k] n = x at *
    have hx : x ≤ 4 := by omega
    interval_cases x <;> first | decide | omega

theorem sound (r n : ℕ) (h : safe r n = true) (k : ℕ) : collatz^[k] n ≤ 39364 := by
  induction r generalizing n k with
  | zero =>
    have := trapped n (by simpa [safe] using h) k
    omega
  | succ r ih =>
    by_cases hn : n ≤ 2
    · have := trapped n (.inl hn) k
      omega
    simp only [safe, if_neg hn, Bool.and_eq_true, decide_eq_true_eq] at h
    cases k with
    | zero => exact h.1
    | succ k => exact ih _ h.2 k

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem cert : ∀ i : Fin 601, safe 144 i = true := by decide +kernel

end SmallOrbits

open SmallOrbits in
theorem OMA.solution : OMA.R_oeis_a208981_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro n _ hu _
  exact ⟨39364, sound 144 n (cert ⟨n,by omega⟩)⟩


