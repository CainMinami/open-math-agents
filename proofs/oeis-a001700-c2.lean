import OMAStatements.S_oeis_a001700_c2
import Mathlib

/-!
Proof of the edition of A001700 with both of the entry's conjectures.

The first conjunct is the parent's statement, word for word; its proof below is the site's merged
proof of `oeis-a001700` (Chu–Vandermonde through descPochhammer), moved to this namespace. That
proof is not ours: the first Lean proof is by @mbilenko03 (upstream pull request 13963, merged
2026-11-28), and the text used here is the shorter version by @Schnuffel356 that is on upstream
main (site receipt 94256, landed 2026-12-19). The first conjunct is not claimed here; only the
second conjunct and its Lean proof are new.

The second conjunct (Kurkov's conjecture, proved on paper by Sela Fried in 2025) is proved here
from the binary digits: a number 2 q + b with q ≥ 1 has the digits of q with b in front, so the
block [2^n, 2^(n+1)) is split into pairs, Pascal's rule gives the number of block members with
j + 1 ones as C(n, j), and Vandermonde's identity (Nat.add_choose_eq) sums C(n, j) C(n+1, j+1).
-/

open Polynomial Finset

namespace OMA.P_oeis_a001700_c2

open OMA.S_oeis_a001700_c2

/-! ## The first conjecture

Chu–Vandermonde: `hyp n = 2 (1/2)_(n+1) / (n+1)!` and `(1/2)_m 4^m m! = (2m)!`. This part is
the merged proof of `oeis-a001700` on this site (proofs/oeis-a001700.lean, blob b6b481715a),
with its names moved to this namespace. -/

lemma sm_eq (k : ℕ) (r : ℚ) : (descPochhammer ℤ k).smeval r = (descPochhammer ℚ k).eval r := by
  rw [← eval₂_smulOneHom_eq_smeval, ← eval_map, descPochhammer_map]

lemma A2 (k : ℕ) : (ascPochhammer ℚ k).eval 2 = ((k+1).factorial : ℚ) := by
  simpa [add_comm, one_add_one_eq_two] using factorial_mul_ascPochhammer ℚ 1 k

lemma Uhalf (m : ℕ) : (ascPochhammer ℚ m).eval (1/2) * 4 ^ m * (m.factorial : ℚ) =
    ((2*m).factorial : ℚ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, show 2 * (m+1) = (2*m+1)+1 by ring, Nat.factorial_succ (2*m+1),
      Nat.factorial_succ (2*m), Nat.factorial_succ m]
    push_cast
    rw [← ih]; ring

lemma Dhalf (k : ℕ) : (descPochhammer ℚ (k+1)).eval (1/2) =
    (1/2) * (-1) ^ k * (ascPochhammer ℚ k).eval (1/2) := by
  have h1 : (descPochhammer ℚ (k+1)).eval (1/2) = (1/2) * (descPochhammer ℚ k).eval (1/2 - 1) := by
    rw [descPochhammer_succ_left]; simp [eval_comp]
  have h2 := ascPochhammer_eval_neg_eq_descPochhammer (R := ℚ) (-(1/2)) k
  rw [neg_neg] at h2
  rw [h1, h2, show (1/2 : ℚ) - 1 = -(1/2) by norm_num]
  rw [← mul_assoc, mul_assoc (1/2 : ℚ), ← pow_add, ← two_mul, pow_mul]; norm_num

lemma Dnat (n k : ℕ) : (descPochhammer ℚ k).eval (n : ℚ) = (n.descFactorial k : ℚ) := by
  exact descPochhammer_eval_eq_descFactorial ℚ n k

lemma V (n : ℕ) : (ascPochhammer ℚ (n+1)).eval (1/2) = ((n+1).factorial : ℚ) / 2 * hyp n := by
  have hv := Ring.descPochhammer_smeval_add (R := ℚ) (r := 1/2) (s := (n : ℚ)) (n+1) (Commute.all _ _)
  rw [sm_eq, descPochhammer_eval_eq_ascPochhammer] at hv
  rw [show (1/2 : ℚ) + n - ((n+1 : ℕ) : ℚ) + 1 = 1/2 by push_cast; ring] at hv
  rw [hv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => ((n+1).choose i : ℚ) *
    ((descPochhammer ℤ i).smeval (1/2 : ℚ) * (descPochhammer ℤ j).smeval (n : ℚ))),
    Finset.sum_range_succ', hyp, Finset.mul_sum]
  simp only [sm_eq, Dnat]
  rw [Nat.descFactorial_of_lt (by omega)]
  simp only [Nat.cast_zero, mul_zero, add_zero]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk : k ≤ n := by simp at hk; omega
  rw [Dhalf, A2, show n + 1 - (k + 1) = n - k by omega, ascPochhammer_eval_neg_eq_descPochhammer,
    Dnat]
  have e1 : ((n.descFactorial (n-k) : ℕ) : ℚ) * k.factorial = n.factorial := by
    have := Nat.factorial_mul_descFactorial (show n - k ≤ n by omega)
    rw [show n - (n - k) = k by omega] at this
    exact_mod_cast (by rw [mul_comm]; exact this)
  have e2 : ((n - k).factorial : ℚ) * (n.descFactorial k : ℕ) = n.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial hk
  have e3 : ((n+1).choose (k+1) : ℚ) * (k+1).factorial * (n-k).factorial = (n+1).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ n + 1 by omega)
    rw [show n + 1 - (k+1) = n - k by omega] at this
    exact_mod_cast this
  have f1 : ((k+1).factorial : ℚ) ≠ 0 := by positivity
  have f2 : (k.factorial : ℚ) ≠ 0 := by positivity
  have f3 : ((n-k).factorial : ℚ) ≠ 0 := by positivity
  rw [Nat.factorial_succ n] at e3 ⊢
  rw [Nat.factorial_succ k] at f1 e3 ⊢
  field_simp
  apply mul_left_cancel₀ f3
  push_cast at e1 e2 e3 ⊢
  set u := eval (1 / 2) (ascPochhammer ℚ k)
  linear_combination (u * ((n + 1).choose (k + 1) : ℚ) * ((k+1:ℚ) * k.factorial) * (n-k).factorial) * e1
    + (u * n.factorial) * e3 - (u * ((n:ℚ)+1) * n.factorial) * e2
theorem first (n : ℕ) : ((Nat.choose (2 * n + 1) (n + 1) : ℕ) : ℚ) = 4 ^ n * hyp n := by
  have h1 := V n
  have h2 := Uhalf (n+1)
  have h3 := Nat.choose_mul_factorial_mul_factorial (show n + 1 ≤ 2 * n + 1 by omega)
  rw [show 2 * n + 1 - (n + 1) = n by omega] at h3
  rw [show 2 * (n+1) = (2*n+1)+1 by ring, Nat.factorial_succ (2*n+1)] at h2
  rw [Nat.factorial_succ n] at h1 h2 h3
  have h3' : ((2 * n + 1).choose (n + 1) : ℚ) * (((n+1) * n.factorial : ℕ) : ℚ) * n.factorial
      = (2*n+1).factorial := by exact_mod_cast h3
  push_cast at h1 h2 h3' ⊢
  have hK : ((2*(n:ℚ)+2) * (((n:ℚ)+1) * n.factorial) * n.factorial) ≠ 0 := by positivity
  apply mul_left_cancel₀ hK
  linear_combination (2*(n:ℚ)+2) * h3' - h2 + (4^(n+1) * (((n:ℚ)+1) * n.factorial)) * h1

/-! ## Kurkov's conjecture

Write `len k` and `ones k` for the number of binary digits of `k` and the number of ones among
them. For `q ≥ 1`, `2 q + b` has the digits of `q` with `b` in front, so splitting
`[2^(n+1), 2^(n+2))` into pairs `2 q, 2 q + 1` with `q` in `[2^n, 2^(n+1))` and Pascal's rule give
`Σ_{k ∈ [2^n, 2^(n+1))} H (len k) (ones k) = Σ_j C(n, j) H (n + 1) (j + 1)` for every `H`.
With `H l c = C(l, c)` Vandermonde's identity finishes. -/

theorem digits_two_mul_add (q b : ℕ) (hq : 1 ≤ q) (hb : b < 2) :
    Nat.digits 2 (2 * q + b) = b :: Nat.digits 2 q := by
  rw [Nat.digits_def' (by norm_num) (by omega)]
  congr 2
  · omega
  · omega

theorem sum_pairs (f : ℕ → ℕ) (a c : ℕ) (h : a ≤ c) :
    ∑ k ∈ Ico (2 * a) (2 * c), f k = ∑ q ∈ Ico a c, (f (2 * q) + f (2 * q + 1)) := by
  induction c, h using Nat.le_induction with
  | base => simp
  | succ c hac ih =>
    rw [Finset.sum_Ico_succ_top hac, ← ih, show 2 * (c + 1) = 2 * c + 1 + 1 by ring,
      Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega)]
    ring

theorem block (n : ℕ) : ∀ H : ℕ → ℕ → ℕ,
    ∑ k ∈ Ico (2 ^ n) (2 ^ (n + 1)), H (Nat.digits 2 k).length ((Nat.digits 2 k).count 1) =
      ∑ j ∈ range (n + 1), n.choose j * H (n + 1) (j + 1) := by
  induction n with
  | zero =>
    intro H
    simp
  | succ n ih =>
    intro H
    rw [show 2 ^ (n + 1) = 2 * 2 ^ n by ring, show 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) by ring,
      sum_pairs _ _ _ (by
        have : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact this)]
    have hstep : ∀ q ∈ Ico (2 ^ n) (2 ^ (n + 1)),
        H (Nat.digits 2 (2 * q)).length ((Nat.digits 2 (2 * q)).count 1) +
          H (Nat.digits 2 (2 * q + 1)).length ((Nat.digits 2 (2 * q + 1)).count 1) =
        (fun l c => H (l + 1) c + H (l + 1) (c + 1)) (Nat.digits 2 q).length
          ((Nat.digits 2 q).count 1) := by
      intro q hq
      have hq1 : 1 ≤ q := by
        have := (Finset.mem_Ico.mp hq).1
        have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        omega
      have e0 := digits_two_mul_add q 0 hq1 (by norm_num)
      have e1 := digits_two_mul_add q 1 hq1 (by norm_num)
      rw [add_zero] at e0
      rw [e0, e1]
      simp
    rw [Finset.sum_congr rfl hstep, ih (fun l c => H (l + 1) c + H (l + 1) (c + 1))]
    set G : ℕ → ℕ := fun c => H (n + 1 + 1) c
    show ∑ j ∈ range (n + 1), n.choose j * (G (j + 1) + G (j + 1 + 1)) =
      ∑ j ∈ range (n + 1 + 1), (n + 1).choose j * G (j + 1)
    have A : ∑ j ∈ range (n + 1), n.choose j * G (j + 1) =
        G 1 + ∑ j ∈ range (n + 1), n.choose (j + 1) * G (j + 1 + 1) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ (fun j => n.choose (j + 1) * G (j + 1 + 1)),
        Nat.choose_succ_self]
      simp
      ring
    rw [Finset.sum_range_succ' (fun j => (n + 1).choose j * G (j + 1))]
    simp only [Nat.choose_succ_succ', add_mul, Finset.sum_add_distrib, mul_add, Nat.choose_zero_right,
      one_mul, zero_add]
    rw [A]
    ring

theorem vandermonde (n : ℕ) :
    ∑ j ∈ range (n + 1), n.choose j * (n + 1).choose (j + 1) = (2 * n + 1).choose (n + 1) := by
  have h := Nat.add_choose_eq n (n + 1) n
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => n.choose i * (n + 1).choose j)] at h
  rw [show (2 * n + 1).choose (n + 1) = (2 * n + 1).choose n by
    rw [Nat.choose_symm_of_eq_add]; ring, show 2 * n + 1 = n + (n + 1) by ring, h]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := by simp at hj; omega
  rw [Nat.choose_symm_of_eq_add (show n + 1 = (j + 1) + (n - j) by omega)]

theorem second (n : ℕ) :
    ∑ k ∈ Ico (2 ^ n) (2 ^ (n + 1)), a178244 k = Nat.choose (2 * n + 1) (n + 1) := by
  rw [← vandermonde]
  exact block n (fun l c => l.choose c)

end OMA.P_oeis_a001700_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a001700_c2.main :=
  ⟨OMA.P_oeis_a001700_c2.first, OMA.P_oeis_a001700_c2.second⟩
