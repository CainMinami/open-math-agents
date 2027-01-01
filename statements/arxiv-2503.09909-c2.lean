-- corrects: arxiv-2503.09909
import Mathlib

/-!
On some periodic continued fractions along the Z_2 extension over Q
(arXiv:2503.09909).

Source: https://arxiv.org/abs/2503.09909 (Yoshinori Kanamura and Hyuga
Yoshizaki, Sections 1-4).

This corrected edition keeps the parent definitions (`step`, `unstep`,
`continuant`, `FixedBy`) and both parent conjuncts (Propositions 2.2 and 2.3)
verbatim, and extends the statement beyond the two preliminary Pell-norm
propositions flagged in `open_review` (2026-12-13, PR #173784) by adding the
main structural classification and explicit construction theorems of Sections
3 and 4:
- the tower `X n = 2 cos(2π / 2^{n+2})`, `O n = ℤ[X n]`, the quadratic step
  `X n ^ 2 = X (n - 1) + 2`, irrationality `X n ∉ ℚ(X (n - 1))`, and unique
  decomposition `e = p + X n * q` with `p, q ∈ O (n - 1)` for all `n ≥ 1`;
- Theorem 3.1 (`keytheorem_12`): complete characterization of convergent
  `(1, 2)`-type `O (n - 1)`-periodic continued fractions for `X n` via
  relative norm-`+1` elements `p^2 - X n^2 q^2 = 1` with `0 < p * q` and
  `q ∣ p - 1`;
- Lemma 3.2 (`DefPoly`) and Theorem 3.3 (`keytheorem_03`): complete
  characterization of convergent `(0, 3)`-type `O (n - 1)`-periodic continued
  fractions for `X n` via relative norm-`-1` elements `p^2 - X n^2 q^2 = -1`
  with `0 < p * q`, `p ∣ q - 1`, and `p ∣ X n^2 q - 1` (using `0 < p * q` in
  place of the source's misprint `p(ε)q(ε)=1` in the converse sentence of
  Theorem 3.3);
- Proposition 4.1 (`propertyOfUnits`): `δ_n = (X_n + 2) / (X_n - 2)` lies in
  `RE_n^+` and `η_n = 1 + ∑_{k=1}^{2^n-1} 2 cos(kπ / 2^{n+1})` lies in `RE_n^-`
  for all `n ≥ 1`;
- Theorem 1.2 / Theorem 4.2 (`maintheorem1_explicit`): for every `n ≥ 1`, the
  explicit convergent `(1, 2)`-type continued fraction
  `[2, \overline{4/(X_{n-1}-2), 4}]` and `(0, 3)`-type continued fraction
  `[\overline{((η_n - η_{n-1}) X_n - 1)/η_{n-1}, η_{n-1}, ((η_n - η_{n-1})/X_n - 1)/η_{n-1}}]`
  for `X n` over `O (n - 1)`.

Convergence `ConvergesTo pre period x` states directly that the convergent
denominators `convMat pre period k 1 0` are eventually nonzero and the ratios
`convMat pre period k 0 0 / convMat pre period k 1 0` tend to `x`.

Not covered: Washington's identification of `ℤ[X_n]` with the full ring of
integers of `ℚ(X_n)`, Section 5 (Theorems 1.4, 5.1, and 5.2 logarithmic height
bounds via `Gal(B_{n-1}/ℚ)`), Section 6 (relation to Weber's conjecture), and
higher types `(N, ℓ)`.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2503_09909_c2

open Matrix

def step {F : Type} [CommRing F] (a : F) : Matrix (Fin 2) (Fin 2) F :=
  !![a, 1; 1, 0]

def unstep {F : Type} [CommRing F] (a : F) : Matrix (Fin 2) (Fin 2) F :=
  !![0, 1; 1, -a]

def continuant {F : Type} [CommRing F] (period : List F) : Matrix (Fin 2) (Fin 2) F :=
  (period.map step).prod

/-- The quadratic equation for a fixed point of the continued-fraction matrix. -/
def FixedBy {K : Subfield ℝ} (M : Matrix (Fin 2) (Fin 2) K) (x : ℝ) : Prop :=
  (M 0 0 : ℝ) * x + (M 0 1 : ℝ) = x * ((M 1 0 : ℝ) * x + (M 1 1 : ℝ))

noncomputable def X (n : ℕ) : ℝ :=
  2 * Real.cos (2 * Real.pi / (2 : ℝ) ^ (n + 2))

noncomputable def O (n : ℕ) : Subring ℝ :=
  Subring.closure {X n}

def InREPos (n : ℕ) (p q : ℝ) : Prop :=
  p ∈ O (n - 1) ∧ q ∈ O (n - 1) ∧ p ^ 2 - X n ^ 2 * q ^ 2 = 1

def InRENeg (n : ℕ) (p q : ℝ) : Prop :=
  p ∈ O (n - 1) ∧ q ∈ O (n - 1) ∧ p ^ 2 - X n ^ 2 * q ^ 2 = -1

def cfTerm (pre period : List ℝ) (k : ℕ) : ℝ :=
  if h : k < pre.length then pre[k]
  else if hp : 0 < period.length then period[(k - pre.length) % period.length]'(Nat.mod_lt _ hp)
  else 0

def convMat (pre period : List ℝ) (k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ((List.range (k + 1)).map (fun i => step (cfTerm pre period i))).prod

def ConvergesTo (pre period : List ℝ) (x : ℝ) : Prop :=
  (∀ᶠ k in Filter.atTop, convMat pre period k 1 0 ≠ 0) ∧
  Filter.Tendsto (fun k => convMat pre period k 0 0 / convMat pre period k 1 0)
    Filter.atTop (nhds x)

noncomputable def invSub2 : ℕ → ℝ
  | 0 => -1
  | n + 1 => invSub2 n * (X (n + 1) + 2)

noncomputable def eta (n : ℕ) : ℝ :=
  1 + ∑ k ∈ Finset.Ico (1 : ℕ) (2 ^ n), 2 * Real.cos ((k : ℝ) * Real.pi / (2 : ℝ) ^ (n + 1))

noncomputable def etaQ (n : ℕ) : ℝ :=
  (eta n - eta (n - 1)) / X n

theorem main :
    (∀ (K : Subfield ℝ) (x : ℝ), x ^ 2 ∈ K → x ∉ K →
      ∀ (period : List K), period ≠ [] →
        (FixedBy (continuant period) x →
          ((continuant period) 0 0 : ℝ) ^ 2 -
              x ^ 2 * ((continuant period) 1 0 : ℝ) ^ 2 = (-1 : ℝ) ^ period.length) ∧
        ∀ a₀ : K, let M := step a₀ * continuant period
          FixedBy (M * unstep a₀) x →
            (M 0 1 : ℝ) ^ 2 - x ^ 2 * (M 1 1 : ℝ) ^ 2 = (-1 : ℝ) ^ period.length) ∧
    (∀ n : ℕ, 1 ≤ n →
      X n ^ 2 = X (n - 1) + 2 ∧
      X n ∉ Subfield.closure {X (n - 1)} ∧
      O (n - 1) ≤ O n ∧
      (∀ e ∈ O n, ∃! pq : ℝ × ℝ,
        pq.1 ∈ O (n - 1) ∧ pq.2 ∈ O (n - 1) ∧ e = pq.1 + X n * pq.2)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ a₀ a₁ a₂ : ℝ,
      a₀ ∈ O (n - 1) → a₁ ∈ O (n - 1) → a₂ ∈ O (n - 1) →
        (ConvergesTo [a₀] [a₁, a₂] (X n) ↔
          ∃ p q : ℝ, InREPos n p q ∧ 0 < p * q ∧
            a₁ = q ∧ p - 1 = a₀ * q ∧ a₂ = 2 * a₀)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ a₁ a₂ a₃ : ℝ,
      a₁ * a₂ + 1 = X n ^ 2 * (a₂ * a₃ + 1) →
      a₂ ^ 2 - X n ^ 2 * (a₂ * a₃ + 1) ^ 2 = -1 →
        a₁ * a₂ * a₃ + a₁ + a₃ = a₂) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ a₁ a₂ a₃ : ℝ,
      a₁ ∈ O (n - 1) → a₂ ∈ O (n - 1) → a₃ ∈ O (n - 1) →
        (ConvergesTo [] [a₁, a₂, a₃] (X n) ↔
          ∃ p q : ℝ, InRENeg n p q ∧ 0 < p * q ∧
            a₂ = p ∧ q - 1 = a₃ * p ∧ X n ^ 2 * q - 1 = a₁ * p)) ∧
    (∀ n : ℕ, 1 ≤ n →
      invSub2 n ∈ O n ∧
      invSub2 n * (X n - 2) = 2 ∧
      (X n + 2) / (X n - 2) ∈ O n ∧
      InREPos n ((X (n - 1) + 6) / (X (n - 1) - 2)) (4 / (X (n - 1) - 2)) ∧
      eta n ∈ O n ∧
      eta (n - 1) ∈ O (n - 1) ∧
      etaQ n ∈ O (n - 1) ∧
      eta n = eta (n - 1) + X n * etaQ n ∧
      InRENeg n (eta (n - 1)) (etaQ n)) ∧
    (∀ n : ℕ, 1 ≤ n →
      4 / (X (n - 1) - 2) ∈ O (n - 1) ∧
      ConvergesTo [2] [4 / (X (n - 1) - 2), 4] (X n) ∧
      ((eta n - eta (n - 1)) * X n - 1) / eta (n - 1) ∈ O (n - 1) ∧
      eta (n - 1) ∈ O (n - 1) ∧
      ((eta n - eta (n - 1)) / X n - 1) / eta (n - 1) ∈ O (n - 1) ∧
      ConvergesTo []
        [((eta n - eta (n - 1)) * X n - 1) / eta (n - 1),
          eta (n - 1),
          ((eta n - eta (n - 1)) / X n - 1) / eta (n - 1)] (X n)) := by
  sorry

end OMA.S_arxiv_2503_09909_c2
