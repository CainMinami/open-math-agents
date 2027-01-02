-- corrects: mo-431223
import Mathlib

/-!
Cycle structure in a random permutation given total number of cycles, https://mathoverflow.net/questions/431223
Credit: @pankajarm
`main` gives the exact law, for every finite `n`, of the cycle counts `C_1, ..., C_n` of a uniform permutation of `n`
points conditioned on `C_1 + ... + C_M = k`, for every `M` (so `M = n` is conditioning on the total number of cycles).
It is the law of independent Poisson variables `Z_ℓ` conditioned on `∑ ℓ Z_ℓ = n` and `Z_1 + ... + Z_M = k`, where the
intensity of `Z_ℓ` is `θ / ℓ` for `ℓ ≤ M` and `1 / ℓ` for `ℓ > M`, and the parameter `θ > 0` is arbitrary. `main` also
records Cauchy's count of the permutations with given cycle counts. Index `i : Fin n` stands for cycle length `i + 1`.
This is a partial answer: it is an exact finite identity (the conditioning relation used by Arratia, Barbour and Tavaré);
the limit as `n` or `M` tends to infinity is not treated.
-/

namespace OMA.S_mo_431223_c2

/-- `cycleCount σ i` is the number of cycles of length `i + 1` of `σ`, fixed points being cycles of length `1`. -/
def cycleCount {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℕ := σ.partition.parts.count ((i : ℕ) + 1)

/-- Number of cycles of length at most `M`, for a vector of cycle counts. -/
def shortCycles {n : ℕ} (M : ℕ) (c : Fin n → ℕ) : ℕ := ∑ i : Fin n, if (i : ℕ) + 1 ≤ M then c i else 0

/-- The vectors of counts with `∑ ℓ c_ℓ = n` and `c_1 + ... + c_M = k`. -/
def admissible (n M k : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ => Finset.range (n + 1)).filter
    fun c => ∑ i : Fin n, ((i : ℕ) + 1) * c i = n ∧ shortCycles M c = k

/-- Probability that independent Poisson variables of intensities `θ / ℓ` (`ℓ ≤ M`) and `1 / ℓ` (`ℓ > M`) equal `c`. -/
noncomputable def poissonWeight {n : ℕ} (M : ℕ) (θ : ℝ) (c : Fin n → ℕ) : ℝ :=
  ∏ i : Fin n, let r : ℝ := (if (i : ℕ) + 1 ≤ M then θ else 1) / ((i : ℕ) + 1)
    Real.exp (-r) * r ^ c i / (c i).factorial

theorem main : ∀ (n M k : ℕ),
    (∀ c ∈ admissible n M k, (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => cycleCount σ = c).card *
      ∏ i : Fin n, ((i : ℕ) + 1) ^ c i * (c i).factorial = n.factorial) ∧
    (∀ (θ : ℝ), 0 < θ → ∀ E : (Fin n → ℕ) → Prop, ∀ [DecidablePred E],
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
          shortCycles M (cycleCount σ) = k ∧ E (cycleCount σ)).card : ℝ) /
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => shortCycles M (cycleCount σ) = k).card =
      (∑ c ∈ (admissible n M k).filter E, poissonWeight M θ c) /
        ∑ c ∈ admissible n M k, poissonWeight M θ c) := by sorry

end OMA.S_mo_431223_c2
