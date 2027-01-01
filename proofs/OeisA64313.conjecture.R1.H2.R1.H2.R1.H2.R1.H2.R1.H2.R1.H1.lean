import OMAReductions.R_OeisA64313_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Source: https://oeis.org/A064313
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0550baddd4d56458489321b230bf151f360c596f/proofs/OeisA64313.conjecture.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean
-- Credit: the preceding range proof for a rational upper bound on k.
-- Credit: @Oceanswave for the division-free formulation.

/-!
For 1201 ≤ n ≤ 1049776, the gap holds on both sides, uniformly over the whole interval L/D ≤ x ≤ U/D.
For each n only two tests are needed. At the largest admissible integer
for the lower endpoint, use the upper endpoint to bound the expression
from above. At the next integer the lower endpoint suffices to bound it
from below. Monotonicity covers all other integers.

The resulting interval free of integers around n²/(4x) - x/12 extends
13956/(12 n²) to the left and 1144/(12 n²) to the right, with both endpoints
excluded. The induction in unpack turns the balanced Boolean computation
into a pointwise statement.
-/

private def D : ℕ := 100000000000000000000
private def L : ℕ := 314159265358979323846
private def U : ℕ := 314159265358979323847

private def pivot (n : ℕ) : ℕ :=
  (3 * D^2 * n^2 - L^2) / (12 * L * D)

private def check (n : ℕ) : Bool :=
  let z := n^2
  let k := pivot n
  let y := 3 * D^2 * z * z
  decide (z * (12 * U * D * k + U^2) + 13956 * U * D ≤ y) &&
    decide (y + 1144 * U * D ≤ z * (12 * L * D * (k+1) + L^2))

private def block : ℕ → ℕ → Bool
  | 0, n => check n
  | d+1, n => block d n && block d (n + 2^d)

private theorem unpack {d a n : ℕ} (ok : block d a = true)
    (lo : a ≤ n) (hi : n < a + 2^d) : check n = true := by
  induction d generalizing a with
  | zero =>
    rw [show n = a by rw [pow_zero] at hi; omega]
    exact ok
  | succ d ih =>
    simp only [block, Bool.and_eq_true] at ok
    rw [pow_succ] at hi
    by_cases h : n < a + 2^d
    · exact ih ok.1 lo h
    · exact ih ok.2 (by omega) (by omega)

private theorem appendBlock {d a : ℕ} (left : block d a = true)
    (right : block d (a + 2^d) = true) : block (d+1) a = true := by
  rw [block, left, right]
  rfl

private theorem mono {u v i j d : ℝ} (u0 : 0 ≤ u) (i0 : 0 ≤ i) (d0 : 0 ≤ d)
    (uv : u ≤ v) (ij : i ≤ j) :
    12*u*d*i + u^2 ≤ 12*v*d*j + v^2 := by
  have hv := u0.trans uv
  gcongr

private theorem separate {n : ℕ} (h : check n = true) (k : ℕ)
    (x : ℝ) (lo : (L : ℝ) ≤ D*x) (hi : (D : ℝ)*x ≤ U) :
    (n : ℝ)^2 * (12*x*k + x^2) + 13956*x ≤ 3*(n : ℝ)^4 ∨
    3*(n : ℝ)^4 + 1144*x ≤ (n : ℝ)^2 * (12*x*k + x^2) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  have hd : (0 : ℝ) < D := by norm_num [D]
  have hd2 := pow_pos hd 2
  have hpos : (0 : ℝ) ≤ D*x := le_trans (Nat.cast_nonneg L) lo
  rcases le_or_gt k (pivot n) with hk | hk
  · left
    have hb : (n : ℝ)^2 * (12*(U : ℝ)*D*pivot n + (U : ℝ)^2) +
        13956*(U : ℝ)*D ≤ 3*(D : ℝ)^2*(n : ℝ)^2*(n : ℝ)^2 := by
      exact_mod_cast h.1
    have he : (k : ℝ) ≤ pivot n := by exact_mod_cast hk
    apply le_of_mul_le_mul_left _ hd2
    calc
      _ = (n : ℝ)^2 * (12*((D : ℝ)*x)*D*k + ((D : ℝ)*x)^2) +
          13956*((D : ℝ)*x)*D := by ring
      _ ≤ (n : ℝ)^2 * (12*(U : ℝ)*D*pivot n + (U : ℝ)^2) +
          13956*(U : ℝ)*D := by
        exact add_le_add (mul_le_mul_of_nonneg_left
          (mono hpos (Nat.cast_nonneg k) hd.le hi he) (sq_nonneg _))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by norm_num)) hd.le)
      _ ≤ _ := by convert hb using 1; ring
  · right
    have hb : 3*(D : ℝ)^2*(n : ℝ)^2*(n : ℝ)^2 + 1144*(U : ℝ)*D ≤
        (n : ℝ)^2 * (12*(L : ℝ)*D*((pivot n : ℝ)+1) + (L : ℝ)^2) := by
      exact_mod_cast h.2
    have he : (pivot n : ℝ)+1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hk
    apply le_of_mul_le_mul_left _ hd2
    calc
      _ = 3*(D : ℝ)^2*(n : ℝ)^2*(n : ℝ)^2 + 1144*((D : ℝ)*x)*D := by ring
      _ ≤ 3*(D : ℝ)^2*(n : ℝ)^2*(n : ℝ)^2 + 1144*(U : ℝ)*D := by
        exact add_le_add le_rfl
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by norm_num)) hd.le)
      _ ≤ _ := hb
      _ ≤ (n : ℝ)^2 * (12*((D : ℝ)*x)*D*k + ((D : ℝ)*x)^2) := by
        exact mul_le_mul_of_nonneg_left
          (mono (Nat.cast_nonneg L) (add_nonneg (Nat.cast_nonneg _) zero_le_one) hd.le lo he)
          (sq_nonneg _)
      _ = _ := by ring

set_option maxHeartbeats 20000000 in
private theorem run1201 : block 15 1201 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
private theorem run33969 : block 15 33969 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
private theorem run66737 : block 15 66737 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
private theorem run99505 : block 15 99505 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
private theorem run132273 : block 15 132273 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
private theorem run165041 : block 15 165041 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
private theorem run197809 : block 15 197809 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
private theorem run230577 : block 15 230577 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
private theorem run263345 : block 15 263345 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
private theorem run296113 : block 15 296113 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
private theorem run328881 : block 15 328881 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
private theorem run361649 : block 15 361649 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
private theorem run394417 : block 15 394417 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
private theorem run427185 : block 15 427185 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
private theorem run459953 : block 15 459953 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
private theorem run492721 : block 15 492721 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
private theorem run525489 : block 15 525489 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
private theorem run558257 : block 15 558257 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
private theorem run591025 : block 15 591025 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
private theorem run623793 : block 15 623793 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
private theorem run656561 : block 15 656561 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
private theorem run689329 : block 15 689329 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
private theorem run722097 : block 15 722097 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
private theorem run754865 : block 15 754865 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
private theorem run787633 : block 15 787633 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
private theorem run820401 : block 15 820401 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
private theorem run853169 : block 15 853169 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
private theorem run885937 : block 15 885937 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
private theorem run918705 : block 15 918705 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
private theorem run951473 : block 15 951473 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
private theorem run984241 : block 15 984241 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
private theorem run1017009 : block 15 1017009 = true := by decide +kernel

private theorem covered : block 20 1201 = true := by
  exact (@appendBlock 19 1201 (@appendBlock 18 1201 (@appendBlock 17 1201 (@appendBlock 16 1201 (@appendBlock 15 1201 run1201
    run33969)
    (@appendBlock 15 66737 run66737
    run99505))
    (@appendBlock 16 132273 (@appendBlock 15 132273 run132273
    run165041)
    (@appendBlock 15 197809 run197809
    run230577)))
    (@appendBlock 17 263345 (@appendBlock 16 263345 (@appendBlock 15 263345 run263345
    run296113)
    (@appendBlock 15 328881 run328881
    run361649))
    (@appendBlock 16 394417 (@appendBlock 15 394417 run394417
    run427185)
    (@appendBlock 15 459953 run459953
    run492721))))
    (@appendBlock 18 525489 (@appendBlock 17 525489 (@appendBlock 16 525489 (@appendBlock 15 525489 run525489
    run558257)
    (@appendBlock 15 591025 run591025
    run623793))
    (@appendBlock 16 656561 (@appendBlock 15 656561 run656561
    run689329)
    (@appendBlock 15 722097 run722097
    run754865)))
    (@appendBlock 17 787633 (@appendBlock 16 787633 (@appendBlock 15 787633 run787633
    run820401)
    (@appendBlock 15 853169 run853169
    run885937))
    (@appendBlock 16 918705 (@appendBlock 15 918705 run918705
    run951473)
    (@appendBlock 15 984241 run984241
    run1017009)))))

private theorem uniform_gap {n : ℕ} (lo : 1200 < n) (hi : n ≤ 1049776)
    (k : ℕ) (x : ℝ) (l : (L : ℝ) ≤ D*x) (u : (D : ℝ)*x ≤ U) :
    (n : ℝ)^2 * (12*x*k + x^2) + 13956*x ≤ 3*(n : ℝ)^4 ∨
    3*(n : ℝ)^4 + 1144*x ≤ (n : ℝ)^2 * (12*x*k + x^2) :=
  separate (unpack covered lo (by omega)) k x l u

theorem OMA.solution : OMA.R_OeisA64313_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n k h₁ h₂ _ near
  have lo : (L : ℝ) ≤ D * Real.pi := by
    norm_num [L,D]
    linarith only [Real.pi_gt_d20]
  have hi : (D : ℝ) * Real.pi ≤ U := by
    norm_num [D,U]
    linarith only [Real.pi_lt_d20]
  rcases uniform_gap h₁ (by omega) k Real.pi lo hi with a | a
  · linarith only [a, Real.pi_pos]
  · have h' := mul_le_mul_of_nonneg_left near (sq_nonneg (n : ℝ))
    linarith only [a, h', Real.pi_pos]

