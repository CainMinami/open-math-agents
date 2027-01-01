import OMAReductions.R_oeis_a087717_R5_H2_R1_H2_R1

-- Credit: @sashaMSU
open OMA.S_oeis_a087717

namespace OrbitCheck

private def hit : ℕ → ℕ → Bool
  | 0, n => decide (n = 3 ∨ n = 19)
  | k+1, n => decide (n = 3 ∨ n = 19) || hit k (step n)

private lemma sound (k n : ℕ) (h : hit k n = true) :
    ∃ j ≤ k, step^[j] n = 3 ∨ step^[j] n = 19 := by
  induction k generalizing n with
  | zero =>
    rw [hit, decide_eq_true_eq] at h
    exact ⟨0, le_rfl, h⟩
  | succ k ih =>
    rw [hit, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨0, Nat.zero_le _, h⟩
    · obtain ⟨j,hj,h⟩ := ih _ h
      exact ⟨j+1, Nat.succ_le_succ hj, by simpa only [Function.iterate_succ_apply] using h⟩

private def scan (s : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => hit 18 (s+k) && scan s k

private def Block (s k : ℕ) := ∀ n : ℕ, s ≤ n → n < s+k → hit 18 n = true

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

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem b0 : Block 2 75 := verify 2 75 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem b1 : Block 77 75 := verify 77 75 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem b2 : Block 152 75 := verify 152 75 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem b3 : Block 227 75 := verify 227 75 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem b4 : Block 302 75 := verify 302 75 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem b5 : Block 377 75 := verify 377 75 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem b6 : Block 452 75 := verify 452 75 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem b7 : Block 527 75 := verify 527 75 (by decide +kernel)

theorem bounded (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 601) :
    ∃ j ≤ 18, step^[j] n = 3 ∨ step^[j] n = 19 := by
  have t : Block 2 600 := join 300 300
    (join 150 150 (join 75 75 b0 b1) (join 75 75 b2 b3))
    (join 150 150 (join 75 75 b4 b5) (join 75 75 b6 b7))
  exact sound _ _ (t n lo (by omega))

end OrbitCheck

theorem OMA.solution : OMA.R_oeis_a087717_R5_H2_R1_H2_R1.H1 := by
  intro p lo hi _ _ _ _ _ _
  obtain ⟨j,_,hj⟩ := OrbitCheck.bounded p (by omega) (by omega)
  exact ⟨j,hj⟩

