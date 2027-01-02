-- corrects: mo-420032
import Mathlib

/-!
Two questions regarding the reverse mathematics of Siegel's lemma, https://mathoverflow.net/questions/420032
Credit: @pankajarm
Background result, not an answer: the pigeonhole derivation of Siegel's lemma, as in François G. Dorais's
comment that the proof uses only the finite pigeonhole principle. (1) For an integer `M × N` matrix with
entries `|aᵢⱼ| ≤ Q` and any `B` with `(NQB + 1)^M < (B + 1)^N`, pigeonhole for the map `[0, B]^N → [0, NQB]^M`
gives `x ≠ 0` with `Ax = 0` and `|xⱼ| ≤ B`. (2) Hence Siegel's lemma: if `M < N` and `Q ≥ 1` there is such
an `x` with `|xⱼ| ≤ ⌊(NQ)^(M/(N-M))⌋`. This is proved in Lean's ordinary logic; provability in EFA,
`RCA₀*` or `WKL₀*` and the weakest pigeonhole principle needed are not covered.
-/

namespace OMA.S_mo_420032_c2

theorem main :
    (∀ (M N Q B : ℕ) (A : Matrix (Fin M) (Fin N) ℤ), (∀ i j, |A i j| ≤ Q) →
      (N * Q * B + 1) ^ M < (B + 1) ^ N →
      ∃ x : Fin N → ℤ, x ≠ 0 ∧ A.mulVec x = 0 ∧ ∀ j, |x j| ≤ B) ∧
    (∀ (M N Q : ℕ) (A : Matrix (Fin M) (Fin N) ℤ), M < N → 1 ≤ Q → (∀ i j, |A i j| ≤ Q) →
      ∃ x : Fin N → ℤ, x ≠ 0 ∧ A.mulVec x = 0 ∧
        ∀ j, |x j| ≤ ⌊((N * Q : ℕ) : ℝ) ^ ((M : ℝ) / ((N : ℝ) - M))⌋₊) := by
  sorry

end OMA.S_mo_420032_c2
