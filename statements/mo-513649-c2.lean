-- corrects: mo-513649
import Mathlib

/-!
Apparent absence of roots of weight enumerator of random binary codes near x=i, https://mathoverflow.net/questions/513649
Credit: @pankajarm
Partial answer, for every binary linear code `C` of length `n`, with weight enumerator `p` and hull `H = C ∩ C^⊥`. Either all weights
in `H` are divisible by 4 and `|p(i)|^2 = |C| |H|`, or `p(i) = 0`; and `p(i) = 0` happens exactly when `H` has a word of weight
`2 mod 4`. So a nonzero `p(i)` has absolute value at least `sqrt |C|`, and then `p` has no root at distance less than
`1 / (3 n sqrt |C|)` from `i`. This disc is explicit but small: the size of the gap seen in the plots for random codes, and the
probability that `p(i) = 0`, are left open here.
-/

namespace OMA.S_mo_513649_c2

open Finset

/-- Hamming weight. -/
def wt {n : ℕ} (w : Fin n → ZMod 2) : ℕ := (univ.filter (fun j => w j ≠ 0)).card

open Classical in
/-- The words of a code, as a finite set. -/
noncomputable def words {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) : Finset (Fin n → ZMod 2) :=
  univ.filter (fun c => c ∈ C)

open Classical in
/-- The hull `C ∩ C^⊥`: the words of `C` orthogonal to all words of `C`. -/
noncomputable def hull {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) : Finset (Fin n → ZMod 2) :=
  (words C).filter (fun c => ∀ d ∈ C, c ⬝ᵥ d = 0)

/-- The weight enumerator `p(x) = ∑_{c ∈ C} x^{|c|}` as a function on the complex plane. -/
noncomputable def p {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (x : ℂ) : ℂ := ∑ c ∈ words C, x ^ wt c

theorem main : ∀ (n : ℕ) (C : Submodule (ZMod 2) (Fin n → ZMod 2)),
    ((∀ h ∈ hull C, 4 ∣ wt h) → ‖p C Complex.I‖ ^ 2 = (words C).card * (hull C).card) ∧
    (p C Complex.I = 0 ↔ ∃ h ∈ hull C, wt h % 4 = 2) ∧
    (p C Complex.I ≠ 0 → Real.sqrt (words C).card ≤ ‖p C Complex.I‖ ∧
      ∀ x : ℂ, 3 * n * Real.sqrt (words C).card * ‖x - Complex.I‖ < 1 → p C x ≠ 0) := by sorry

end OMA.S_mo_513649_c2
