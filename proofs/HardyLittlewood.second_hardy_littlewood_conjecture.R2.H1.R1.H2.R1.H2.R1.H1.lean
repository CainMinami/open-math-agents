import OMAReductions.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H1_R1_H2_R1_H2_R1
import Mathlib

-- Reused by lts-wiki: OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H1_R1_H2_R1_H2_R1.H1 states the same proposition as OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R2_H1_R1_H2_R1_H2_R1.H1,
-- solved in proofs/HardyLittlewood.second_hardy_littlewood_conjecture.R1.H2.R2.H1.R1.H2.R1.H2.R1.H1.lean (LTS a5036d6). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a5036d6aee1c9f1a221e194b7dea859cb1c35129/proofs/HardyLittlewood.second_hardy_littlewood_conjecture.R1.H2.R2.H1.R1.H2.R1.H2.R1.H1.lean (via LTS Wiki)

/-! The tangent bound log n ≤ (n + 5223)/900 reduces the whole
interval to one exact integer computation. -/
-- Credit: @sashaMSU. Trial division adapted from my A238568 proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/427885
open scoped Nat.Prime
namespace PrimeEnvelope


private def trial (n d : ℕ) : ℕ → Bool
  | 0 => true
  | t+1 => if n < d*d then true else (n % d != 0) && trial n (d+1) t

private def prime (n : ℕ) : Bool := decide (2 ≤ n) && trial n 2 n


private lemma trial_spec (n d t : ℕ) (ht : n.sqrt < d+t) :
    trial n d t = true ↔ ∀ m, d ≤ m → m ≤ n.sqrt → ¬ m ∣ n := by
  induction t generalizing d with
  | zero =>
    rw [trial]
    exact iff_of_true rfl (fun m h h' => by omega)
  | succ t ih =>
    rw [trial]
    split
    · have h : n.sqrt < d := lt_of_not_ge (fun he =>
        (show n < d*d by assumption).not_ge (Nat.le_sqrt.mp he))
      exact iff_of_true rfl (fun m h₁ h₂ => by omega)
    · have hd : d ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
      rw [Bool.and_eq_true, bne_iff_ne, ih _ (by omega), ne_eq, ← Nat.dvd_iff_mod_eq_zero]
      constructor
      · rintro ⟨h,h'⟩ m hm hm'
        rcases hm.eq_or_lt with rfl | lt
        · exact h
        exact h' m lt hm'
      · exact fun h => ⟨h d le_rfl hd, fun m hm => h m (by omega)⟩

private lemma prime_spec (n : ℕ) : prime n = true ↔ n.Prime := by
  rw [prime, Bool.and_eq_true, decide_eq_true_eq, trial_spec, Nat.prime_def_le_sqrt]
  have := Nat.sqrt_le_self n
  omega


private def scan (a c : ℕ) : ℕ → Bool
  | 0 => true
  | t+1 => decide (a ≤ 647 ∨ c * (a+5223)^2 ≤ a*900*(a+5223+1170)) &&
    scan (a+1) (c + if prime (a+1) then 1 else 0) t

private lemma scan_sound {a c t : ℕ} (hc : c = π a) (h : scan a c t)
    {n : ℕ} (hn : 647 < n) (lo : a ≤ n) (hi : n < a+t) :
    π n * (n+5223)^2 ≤ n*900*(n+5223+1170) := by
  induction t generalizing a c with
  | zero => omega
  | succ t ih =>
    rw [scan,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases lo.eq_or_lt with rfl | lt
    · rw [← hc]; exact h.1.resolve_left (by omega)
    apply ih _ h.2 lt (by omega)
    rw [hc]
    simp only [prime_spec, Nat.primeCounting, Nat.primeCounting', Nat.count_succ (p := Nat.Prime) (a+1)]

set_option maxRecDepth 8192 in
private theorem verified : scan 0 0 1295 = true := by decide +kernel

private lemma tangent {x : ℝ} (hx : 0 < x) : Real.log x ≤ (x+5223)/900 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < x/900 by positivity)
  rw [Real.log_div hx.ne' (by norm_num)] at h
  have e : Real.log 900 = 2*(Real.log 2 + Real.log 3 + Real.log 5) := by
    rw [show (900:ℝ) = (2*3*5)^2 by norm_num,Real.log_pow,
      Real.log_mul (by norm_num) (by norm_num),Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]

end PrimeEnvelope
open PrimeEnvelope

theorem OMA.solution : OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hn hu
  have hp : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hl := Real.log_pos hp
  have he := tangent (show (0:ℝ) < n by linarith)
  have hc : (π n : ℝ) * ((n:ℝ)+5223)^2 ≤ (n:ℝ)*900*(n+5223+1170) := by
    exact_mod_cast scan_sound (by simp) verified hn (by omega) (by omega)
  calc
    _ ≤ (n:ℝ) / ((n+5223)/900) * (1 + 13 / (10*((n+5223)/900))) := by
      field_simp
      linarith
    _ ≤ _ := by
      gcongr

