-- corrects: mo-449793
import Mathlib

/-!
# Fourier expansion of random Boolean functions (with optional planted spike)

Source: https://mathoverflow.net/questions/449793 (score 2, 0 answers, 0 comments)
Formalization of parent `mo-449793`: AI-generated with Codex, submitted by @Genbox.
Credit: @Genbox, @yhay81

Corrected edition of `mo-449793`, which only checked by explicit summation over the four
functions `Fin 2 → Bool` that the mean squared Walsh coefficients at weights `0` and `1` equal
`1 / 2` for `n = 1` and one output bit, with no general dimension `n`, no concentration bounds,
no weight distribution, and no planted-spike analysis.

This edition states, for every dimension `n : ℕ` on the Boolean cube `Cube n := Fin n → Bool`
with Walsh characters `χ β x = (-1) ^ |{i | β i = true ∧ x i = true}|` and normalized Walsh
coefficients `walsh f α β = 2^{-n} ∑_x χ α (f x) χ β x`:
1. Deterministic properties: for `α = 0`, `walsh f 0 β = 1` if `β = 0` else `0`; and Parseval's
   identity `∑_β (walsh f α β) ^ 2 = 1` holds for every `f` and `α`.
2. Unspiked uniformly random `f : Cube n → Cube n`, for every `α ≠ 0` and all `α' ≠ 0`, `β, β'`:
   - exact mean `0`;
   - exact covariance `if α = α' ∧ β = β' then 1 / 2^n else 0` (so variance `1 / 2^n`, independent
     of the frequency weight `|β|`);
   - exact fourth moment `(3 · 2^n - 2) / 2^{3n}`;
   - exact sub-Gaussian tail `P(|walsh f α β| ≥ t) ≤ 2 exp(-2^n t^2 / 2)` for all `t > 0`;
   - weight-`k` expected energy `E[∑_{|β|=k} (walsh f α β)^2] = C(n, k) / 2^n` and concentration
     around weight `n / 2`: for `n ≥ 1` and `ε > 0`, the expected total energy at frequencies with
     `||β| - n / 2| ≥ ε n` is at most `1 / (4 n ε^2)`.
3. Planted spike on `S : Finset (Cube n)` (`f x = y₀` on `S`, independent uniform on `Sᶜ`), for
   every `α ≠ 0`, `α' ≠ 0`, `β, β'`:
   - exact mean `χ α y₀ · 2^{-n} ∑_{x ∈ S} χ β x` (and `χ α y₀ · |S| / 2^n` at `β = 0`);
   - exact covariance `(if α = α' then ∑_{x ∈ Sᶜ} χ β x χ β' x else 0) / 2^{2n}` and variance
     `(2^n - |S|) / 2^{2n}`;
   - exact total squared bias `∑_β (E_S[walsh f α β])^2 = |S| / 2^n`;
   - exact mean squared DC coefficient `(|S|^2 + (2^n - |S|)) / 2^{2n}`, strictly exceeding the
     unspiked value `1 / 2^n` whenever `2 ≤ |S|`;
   - exact sub-Gaussian tail around the spike mean for all `t > 0`:
     `P_S(|walsh f α β - E_S[walsh f α β]| ≥ t) ≤ 2 exp(-2^{2n} t^2 / (2 (2^n - |S|)))` when
     `|S| < 2^n`, and `0` when `|S| = 2^n`.
4. The original `n = 1` rational identity of `mo-449793`.

Not covered: exact limiting joint distribution (e.g., multivariate Gaussian CLT as `n → ∞`) or
spike-detection thresholds under adaptive adversaries.
-/

namespace OMA.S_mo_449793_c2

open scoped BigOperators Classical

/-- The `n`-dimensional Boolean cube `{0, 1}^n`. -/
abbrev Cube (n : ℕ) := Fin n → Bool

/-- The all-zero vector in `Cube n`. -/
def zeroVec (n : ℕ) : Cube n := fun _ => false

/-- The Hamming weight of a Boolean vector. -/
def weight {n : ℕ} (x : Cube n) : ℕ :=
  (Finset.univ.filter fun i => x i = true).card

/-- The Walsh character `χ_β(x) = (-1)^{⟨β, x⟩}`. -/
def chi {n : ℕ} (β x : Cube n) : ℝ :=
  (-1 : ℝ) ^ ((Finset.univ.filter fun i => β i = true ∧ x i = true).card)

/-- The normalized Walsh coefficient of `x ↦ χ_α(f x)` at frequency `β`. -/
noncomputable def walsh {n : ℕ} (f : Cube n → Cube n) (α β : Cube n) : ℝ :=
  (∑ x : Cube n, chi α (f x) * chi β x) / (2 ^ n : ℝ)

/-- Expectation under the uniform distribution on all maps `Cube n → Cube n`. -/
noncomputable def uniformAvg {n : ℕ} (Φ : (Cube n → Cube n) → ℝ) : ℝ :=
  (∑ f : Cube n → Cube n, Φ f) / (Fintype.card (Cube n → Cube n) : ℝ)

/-- Probability under the uniform distribution on all maps `Cube n → Cube n`. -/
noncomputable def uniformProb {n : ℕ} (P : (Cube n → Cube n) → Prop) : ℝ :=
  ((Finset.univ.filter P).card : ℝ) / (Fintype.card (Cube n → Cube n) : ℝ)

/-- Extend values `g` outside `S` by planting the constant value `y₀` on `S`. -/
def spikeMap {n : ℕ} (S : Finset (Cube n)) (y₀ : Cube n)
    (g : {x : Cube n // x ∉ S} → Cube n) (x : Cube n) : Cube n :=
  if h : x ∈ S then y₀ else g ⟨x, h⟩

/-- Expectation under a planted spike `f(x) = y₀` on `S` and uniform independent values on `Sᶜ`. -/
noncomputable def spikeAvg {n : ℕ} (S : Finset (Cube n)) (y₀ : Cube n)
    (Φ : (Cube n → Cube n) → ℝ) : ℝ :=
  (∑ g : {x : Cube n // x ∉ S} → Cube n, Φ (spikeMap S y₀ g)) /
    (Fintype.card ({x : Cube n // x ∉ S} → Cube n) : ℝ)

/-- Probability under a planted spike `f(x) = y₀` on `S` and uniform independent values on `Sᶜ`. -/
noncomputable def spikeProb {n : ℕ} (S : Finset (Cube n)) (y₀ : Cube n)
    (P : (Cube n → Cube n) → Prop) : ℝ :=
  ((Finset.univ.filter fun g : {x : Cube n // x ∉ S} → Cube n => P (spikeMap S y₀ g)).card : ℝ) /
    (Fintype.card ({x : Cube n // x ∉ S} → Cube n) : ℝ)

/-- Exact Walsh spectrum, moments, weight energy concentration, sub-Gaussian tail, and
planted-spike analysis for uniformly random maps `Cube n → Cube n`, plus the `n = 1` case of
`mo-449793`. -/
theorem main :
    (∀ (n : ℕ) (f : Cube n → Cube n) (β : Cube n),
      walsh f (zeroVec n) β = if β = zeroVec n then 1 else 0) ∧
    (∀ (n : ℕ) (f : Cube n → Cube n) (α : Cube n),
      ∑ β : Cube n, walsh f α β ^ 2 = 1) ∧
    (∀ (n : ℕ) (α α' β β' : Cube n), α ≠ zeroVec n → α' ≠ zeroVec n →
      uniformAvg (fun f => walsh f α β) = 0 ∧
      uniformAvg (fun f => walsh f α β * walsh f α' β') =
        (if α = α' ∧ β = β' then (1 : ℝ) / (2 ^ n : ℝ) else 0) ∧
      uniformAvg (fun f => walsh f α β ^ 4) =
        (3 * (2 ^ n : ℝ) - 2) / (2 ^ n : ℝ) ^ 3 ∧
      (∀ t : ℝ, 0 < t →
        uniformProb (fun f => t ≤ |walsh f α β|) ≤
          2 * Real.exp (-((2 ^ n : ℝ) * t ^ 2 / 2)))) ∧
    (∀ (n : ℕ) (α : Cube n), α ≠ zeroVec n →
      (∀ k : ℕ,
        uniformAvg (fun f => ∑ β ∈ Finset.univ.filter (fun β : Cube n => weight β = k),
            walsh f α β ^ 2) = (Nat.choose n k : ℝ) / (2 ^ n : ℝ)) ∧
      (∀ ε : ℝ, 1 ≤ n → 0 < ε →
        uniformAvg (fun f => ∑ β ∈ Finset.univ.filter
            (fun β : Cube n => ε * (n : ℝ) ≤ |(weight β : ℝ) - (n : ℝ) / 2|),
            walsh f α β ^ 2) ≤ 1 / (4 * (n : ℝ) * ε ^ 2))) ∧
    (∀ (n : ℕ) (S : Finset (Cube n)) (y₀ α α' β β' : Cube n),
      α ≠ zeroVec n → α' ≠ zeroVec n →
      spikeAvg S y₀ (fun f => walsh f α β) =
        chi α y₀ * (∑ x ∈ S, chi β x) / (2 ^ n : ℝ) ∧
      spikeAvg S y₀ (fun f => walsh f α (zeroVec n)) =
        chi α y₀ * (S.card : ℝ) / (2 ^ n : ℝ) ∧
      spikeAvg S y₀ (fun f =>
        (walsh f α β - spikeAvg S y₀ (fun h => walsh h α β)) *
        (walsh f α' β' - spikeAvg S y₀ (fun h => walsh h α' β'))) =
        (if α = α' then (∑ x ∈ Sᶜ, chi β x * chi β' x) / (2 ^ n : ℝ) ^ 2 else 0) ∧
      spikeAvg S y₀ (fun f =>
        (walsh f α β - spikeAvg S y₀ (fun h => walsh h α β)) ^ 2) =
        ((2 ^ n - S.card : ℕ) : ℝ) / (2 ^ n : ℝ) ^ 2 ∧
      (∑ γ : Cube n, spikeAvg S y₀ (fun f => walsh f α γ) ^ 2) =
        (S.card : ℝ) / (2 ^ n : ℝ) ∧
      spikeAvg S y₀ (fun f => walsh f α (zeroVec n) ^ 2) =
        ((S.card : ℝ) ^ 2 + ((2 ^ n - S.card : ℕ) : ℝ)) / (2 ^ n : ℝ) ^ 2 ∧
      (2 ≤ S.card →
        1 / (2 ^ n : ℝ) < spikeAvg S y₀ (fun f => walsh f α (zeroVec n) ^ 2)) ∧
      (∀ t : ℝ, 0 < t →
        spikeProb S y₀ (fun f => t ≤ |walsh f α β - spikeAvg S y₀ (fun h => walsh h α β)|) ≤
          if S.card < 2 ^ n then
            2 * Real.exp (-((2 ^ n : ℝ) ^ 2 * t ^ 2) / (2 * ((2 ^ n - S.card : ℕ) : ℝ)))
          else 0)) ∧
    ((∑ f : Fin 2 → Bool, (((if f 0 then (1 : ℚ) else -1) + (if f 1 then 1 else -1)) / 2) ^ 2) / 4 = 1 / 2 ∧
     (∑ f : Fin 2 → Bool, (((if f 0 then (1 : ℚ) else -1) - (if f 1 then 1 else -1)) / 2) ^ 2) / 4 = 1 / 2) := by
  sorry

end OMA.S_mo_449793_c2
