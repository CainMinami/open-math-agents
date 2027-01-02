import OMAReductions.R_oeis_a370662_R1_H1_R1

-- Credit: @sashaMSU
/- Test just the 26 least significant ternary digits. In this range
they suffice for both parities, without computing full digit lists. -/
namespace TernaryCheck

private def hit : ℕ → ℕ → Bool
  | 0, _ => false
  | k+1, n => decide (n % 3 = 2) || hit k (n/3)

private lemma zero (k : ℕ) : hit k 0 = false := by
  induction k with
  | zero => rfl
  | succ k ih => simp [hit, ih]

private lemma sound (k n : ℕ) (h : hit k n = true) : 2 ∈ Nat.digits 3 n := by
  induction k generalizing n with
  | zero => contradiction
  | succ k ih =>
    have hn : n ≠ 0 := by intro e; rw [e, zero] at h; contradiction
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 3) hn, List.mem_cons]
    rw [hit, Bool.or_eq_true, decide_eq_true_eq] at h
    exact h.imp Eq.symm (ih _)

private def scan (s : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => hit 26 (2^(s+k)-1) && scan s k

private def Block (s k : ℕ) := ∀ n : ℕ, s ≤ n → n < s+k → hit 26 (2^n-1) = true

private lemma verify (s k : ℕ) (h : scan s k = true) : Block s k := by
  induction k with
  | zero => intro n hn hk; omega
  | succ k ih =>
    rw [scan, Bool.and_eq_true] at h
    intro n hn hk
    by_cases he : n = s+k
    · exact he.symm ▸ h.1
    · exact ih h.2 n hn (by omega)

private lemma join {s : ℕ} (a b : ℕ) (l : Block s a) (r : Block (s+a) b) :
    Block s (a+b) := by
  intro n hn hk
  by_cases h : n < s+a
  · exact l n hn h
  · exact r n (by omega) (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem b0 : Block 9 1024 := verify 9 1024 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem b1 : Block 1033 1024 := verify 1033 1024 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem b2 : Block 2057 1024 := verify 2057 1024 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem b3 : Block 3081 1024 := verify 3081 1024 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem b4 : Block 4105 1024 := verify 4105 1024 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem b5 : Block 5129 1024 := verify 5129 1024 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem b6 : Block 6153 1024 := verify 6153 1024 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem b7 : Block 7177 1024 := verify 7177 1024 (by decide +kernel)

theorem bounded (r : ℕ) (lo : 9 ≤ r) (hi : r ≤ 8200) : 2 ∈ Nat.digits 3 (2^r-1) := by
  have t : Block 9 8192 := (join 4096 4096 (join 2048 2048 (join 1024 1024 b0 b1) (join 1024 1024 b2 b3)) (join 2048 2048 (join 1024 1024 b4 b5) (join 1024 1024 b6 b7)))
  exact sound _ _ (t r lo (by omega))

end TernaryCheck

theorem OMA.solution : OMA.R_oeis_a370662_R1_H1_R1.H1 := by
  intro r lo hi _
  exact ⟨2, TernaryCheck.bounded r lo (by omega), le_rfl⟩

