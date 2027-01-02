-- corrects: arxiv-2209.04597
import Mathlib

/-!
Calabi-Yau varieties of large index, https://arxiv.org/abs/2209.04597
(Louis Esser, Burt Totaro, Chengxi Wang)

Question (Conjecture 3.4 of the paper, the version for pairs): among klt Calabi-Yau pairs `(X, D)` of
dimension `n` with standard coefficients (all coefficients of `D` are `1 - 1/b`), is the largest
index `(s_n - 1)(2 s_n - 3)`, with `s_0 = 2, s_1 = 3, s_2 = 7, ...` Sylvester's sequence? The values are `6`
for `n = 1` and `66` for `n = 2`.

Partial answer, for the pairs `(Pⁿ, Σ (1 - 1/b_i) H_i)` with any number of hyperplanes in general position:
* `n = 1` (here these are all the pairs on `P¹`): the indices are exactly `2, 3, 4, 6`, so the maximum
  is the conjectured `6`;
* `n = 2`: the largest index is `42`, so no pair of this kind reaches `66`;
* every `n ≥ 1`: the index `s_(n+1) - 1` occurs (`6`, `42`, `1806`, ...).
The first point is called elementary in the paper, and the third is its remark on Liu's example (3.1).
The paper also proves the conjecture for `n = 2`, by K3 surfaces; we did not check whether the value `42`
for line arrangements is in the literature. Not covered: pairs on other varieties, upper bounds for
`n ≥ 3`, and the conjectures on varieties without boundary (4.2 and 7.10).

Modelling: `Pⁿ` has canonical class of degree `-(n+1)`, so the pair is Calabi-Yau when
`Σ (1 - 1/b_i) = n + 1`; it is klt because all coefficients are below `1` and the hyperplanes are in general
position. For such a pair `m (K + D) ~ 0` means that `m (1 - 1/b_i)` is an integer for every `i`.
This dictionary is standard and is not formalized. Hyperplanes with `b_i = 1` have coefficient
`0` and are left out.
The parent stated Lemma 5.4 of the paper, a vanishing sum over residues, with no index in it.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2209_04597_c2

/-- `(Pⁿ, Σ (1 - 1/b_i) H_i)` is a Calabi-Yau pair with `r` hyperplanes of positive coefficient. -/
def IsCYPair (n r : ℕ) (b : Fin r → ℕ) : Prop :=
  (∀ i, 2 ≤ b i) ∧ ∑ i, (1 - 1 / (b i : ℚ)) = n + 1

/-- `m` is the index: the least positive integer for which `m D` has integral coefficients. -/
def IsIndex {r : ℕ} (b : Fin r → ℕ) (m : ℕ) : Prop :=
  IsLeast {m : ℕ | 0 < m ∧ ∀ i, ∃ z : ℤ, (m : ℚ) * (1 - 1 / (b i : ℚ)) = z} m

/-- The indices of the Calabi-Yau pairs of this kind in dimension `n`. -/
def indices (n : ℕ) : Set ℕ := {m | ∃ (r : ℕ) (b : Fin r → ℕ), IsCYPair n r b ∧ IsIndex b m}

/-- Sylvester's sequence `2, 3, 7, 43, 1807, ...`. -/
def sylv : ℕ → ℕ
  | 0 => 2
  | k + 1 => sylv k * (sylv k - 1) + 1

theorem main : indices 1 = {2, 3, 4, 6} ∧ IsGreatest (indices 2) 42 ∧
    ∀ n : ℕ, 1 ≤ n → sylv (n + 1) - 1 ∈ indices n := by sorry

end OMA.S_arxiv_2209_04597_c2
