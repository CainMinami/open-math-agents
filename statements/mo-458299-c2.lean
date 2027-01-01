-- corrects: mo-458299
import Mathlib

/-!
MathOverflow 458299. We answer the smaller-workspace alternative.
The input is read-only. Count live real scalars including the result, excluding
loop indices and control (a fixed number of machine words for this loop nest).
Arithmetic counts additions and multiplications, including accumulation into zero.
-/
namespace OMA.S_mo_458299_c2

abbrev Tensor (M N P : ℕ) := Fin M → Fin N → Fin P → ℝ

noncomputable def cube {M N P : ℕ} (T : Tensor M N P) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ d, ∑ p, ∑ q, ∑ j, ∑ i, ∑ r, ∑ s, ∑ l, ∑ k,
    T a i p * T b j p * T c i q * T d j q * T a k r * T b l r * T c k s * T d l s

/-- A scalar program indexed by workspace and arithmetic count.
A product saves the left value while evaluating the right and overwrites
an operand. Squaring is in place. A loop holds one running accumulator,
reusing the same scratch area for every iteration. Bodies are indexed by
the loop counter, with no access to input values except through load. -/
inductive Prog (M N P : ℕ) : ℕ → ℕ → Type where
  | load (a : Fin M) (i : Fin N) (p : Fin P) : Prog M N P 1 0
  | mul {u v t w : ℕ} (x : Prog M N P u t) (y : Prog M N P v w) :
      Prog M N P (max u (1 + v)) (t + w + 1)
  | square {u t : ℕ} (x : Prog M N P u t) : Prog M N P u (t + 1)
  | loop {n u t : ℕ} (body : Fin n → Prog M N P u t) :
      Prog M N P (1 + u) (n * (t + 1))

noncomputable def eval {M N P : ℕ} (T : Tensor M N P) :
    {u t : ℕ} → Prog M N P u t → ℝ
  | _, _, .load a i p => T a i p
  | _, _, .mul x y => eval T x * eval T y
  | _, _, .square x => eval T x ^ 2
  | _, _, .loop body => ∑ i, eval T (body i)

/-- A single input-independent program per shape. Its workspace is strictly
smaller than the materialized intermediate alone as soon as N*P ≥ 4. -/
theorem main : ∀ (M N P : ℕ), 0 < M → 0 < N → 0 < P →
    ∃ (u t : ℕ) (e : Prog M N P u t),
      (∀ T : Tensor M N P, eval T e = cube T) ∧
      u ≤ 10 ∧ (4 ≤ N * P → u < N^2 * P^2) ∧
      t = M^4 * (P^2 * (4 * N + 2) + P + 2) + M^3 + M^2 + M := by sorry

end OMA.S_mo_458299_c2
