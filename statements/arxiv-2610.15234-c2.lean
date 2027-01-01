-- corrects: arxiv-2610.15234
import Mathlib

/-!
# Quantum Pick's theorem in one dimension, Gauss sums, carry-over, and Bernoulli multiplication

Source: Moris Metin Bardavid and Ruth Lawrence, *Quantum Pick's Theorem in two dimensions*,
https://arxiv.org/abs/2610.15234 (`qpt.tex`).

Parent issue: `statements/arxiv-2610.15234.lean` (PR `#209883`; flagged
`2026-12-13` in `open_review.json`; no `Credit:` header in parent statement) states only
Lemma 2.1 (`¬ p ∣ a.den → ¬ p ∣ (Ring.choose a n).den`). It omits the formal power series
and cyclotomic congruence machinery (Sections 2–3), symbolic Bernoulli integration, the
carry-over theorems, Bernoulli multiplication (Section 4), and the one-dimensional Quantum
Pick's Theorem (Conjecture 1 in dimension 1, Theorem `1dqpt`, Section 5).

What is stated here (in `theorem main`):
1. **Parent Lemma 2.1 (`lem:combinationbelongs`) verbatim:** for any prime `p`, rational `a`,
   and `n : ℕ`, `¬ p ∣ a.den → ¬ p ∣ (Ring.choose a n).den`.
2. **Lemma `P(z, R)` characterization (`lem:P(z,R)characterization`):** for any prime `K`
   and `p : Polynomial ℚ`, `p(ℤ) ⊆ ℤ_{(K)}` iff all forward differences `Δ^r p(0)` lie in
   `ℤ_{(K)}` iff `p` is a `ℤ_{(K)}`-linear combination of binomial polynomials `Ring.choose · r`.
3. **Formal `q`-powers and cyclotomic congruence (`lem:qpoweralpha`, `lem:gammaKlemma`,
   `prop:modKmodphiK`):** in `ℚ⟦X⟧` (writing `h = X`, `q = 1 + h`, `Φ_K(1 + h) = ∑_{j<K} (1+h)^j`),
   `qPow 0 = 1`, `qPow (a + b) = qPow a * qPow b`, `qPow m = (1 + X)^m`, `qPow a ∈ ℤ_{(K)}⟦X⟧`
   for `a ∈ ℤ_{(K)}`, and for every odd prime `K` and `a, b ∈ ℤ_{(K)}`,
   `qPow a ≡ qPow b (mod Φ_K)` in `ℤ_{(K)}⟦X⟧` iff `a ≡ b (mod K ℤ_{(K)})`.
4. **Linear and quadratic Gauss sums (`lem:qazsum`, `lem:easyGauss`, `lem:BinteasyGauss`):**
   for every odd prime `K` and `a ∈ ℤ_{(K)}`, `∑_{z<K} q^{az} ≡ K` if `a ≡ 0 (mod K ℤ_{(K)})`
   and `≡ 0` otherwise; and for `a, b, c ∈ ℤ_{(K)}` with `a ≢ 0 (mod K ℤ_{(K)})`,
   `∫_B^{K+B} q^{a z^2 + b z + c} dz ≡ (a / K) q^{c - b^2/(4a)} G_K (mod Φ_K)`, where
   `G_K = ∑_{r<K} q^{r^2}` and `(a / K)` is `legendreSym K (a.num * a.den)`.
5. **Symbolic Bernoulli integration and carry-over (`lem:EulerMaclaurin`,
   `lem:integralcombination`, `lem:Bintegralbelonging`, `thm:carry-overlemma2`,
   `lem:1dcarry-overcorollary`):** exact Euler–Maclaurin evaluation on integer intervals,
   `∫_B^{x+B} (z)_n / n! dz = Ring.choose x (n + 1)`, integrality `bIntQ a b f ∈ ℤ_{(K)}⟦X⟧`
   for `f ∈ ℤ_{(K)}[z]` and `a, b ∈ ℤ_{(K)}`, and the 1D carry-over congruence
   `∫_{a+B}^{b+B} q^{f(z)} dz ≡ ((b - a) / K) ∫_B^{K+B} q^{f(z)} dz (mod Φ_K)` whenever
   `a ≡ b (mod K ℤ_{(K)})`.
6. **Bernoulli multiplication and reverse multiplication (`lem:Bernoullimultiplicationlemma`):**
   for all `m ≥ 1`, `n : ℕ`, and `x : ℚ`, (requiring `m ≥ 1` so `m^(1-n)` is well defined at `n ≥ 1`),
   `∑_{r<m} B_n(x + r/m) = m^{1-n} B_n(m x)` and
   `∑_{r<m} B_n(x - r/m) = (-1)^n m^{1-n} B_n(m (1 - x))`.
7. **One-dimensional Quantum Pick's Theorem (`thm:1dqpt`, Conjecture 1 for `n = 1`):**
   for all `α < β` in `ℚ`, all `a, b, c ∈ ℚ` with `a ≠ 0`, and every odd prime `K` not
   dividing the denominators of `α, β, a, b, c` nor the numerator of `a`:
   - `S_K([α, β]) ∈ ℤ_{(K)}⟦X⟧`,
   - `S_K([α, β]) ≡ ∫_{[Kα, Kβ]} q^{f(z)} dz + (β - α) (a / K) q^{c - b^2/(4a)} G_K (mod Φ_K)`,
   - the codimension-zero term `∫_{[Kα, Kβ]} q^{f(z)} dz` depends on `K` only modulo
     `lcm(α.den, β.den)`, and
   - concatenation additivity holds for both `∫_{[Kα, Kβ]}` (exact) and `S_K` (mod `Φ_K`)
     with overlap term `q^{f(0)} δ_{Kβ ∈ ℤ}`.

Not covered: the two-dimensional Quantum Pick's Theorem (Section 6), the uniqueness of general
`G`-decompositions (Sections 3.4–3.5, `cor:uniqueuptophiK`, `prop:noalmostindepG`,
`thm:uniquenessinarbitrarydimension`), the analytic
almost-modularity assertion in part (5) of Conjecture 1, and the integral representation of
Section 7. Note that `thm:1dqpt` writes quadratic without repeating `a ≠ 0`; `a ≠ 0` is stated
explicitly here so the critical value `c - b^2 / (4 a)` is defined.

Credit: @yhay81.
-/

namespace OMA.S_arxiv_2610_15234_c2

open scoped BigOperators PowerSeries

/-- Membership in the localization `ℤ_{(K)}` (for prime `K`). -/
def isLocalInt (K : ℕ) (a : ℚ) : Prop := ¬ K ∣ a.den

/-- Congruence `a ≡ b (mod K ℤ_{(K)})`. -/
def localCong (K : ℕ) (a b : ℚ) : Prop :=
  isLocalInt K a ∧ isLocalInt K b ∧ (K : ℤ) ∣ (a - b).num

/-- Membership in `ℤ_{(K)}⟦X⟧ ⊆ ℚ⟦X⟧`. -/
def localSeries (K : ℕ) (φ : PowerSeries ℚ) : Prop :=
  ∀ n : ℕ, isLocalInt K (PowerSeries.coeff n φ)

/-- The polynomial `Φ_K(1 + X) = ∑_{j=0}^{K-1} (1 + X)^j` in `ℚ⟦X⟧`. -/
noncomputable def phiK (K : ℕ) : PowerSeries ℚ :=
  ∑ j ∈ Finset.range K, (1 + PowerSeries.X) ^ j

/-- Congruence `φ ≡ ψ (mod Φ_K(1 + X))` inside `ℤ_{(K)}⟦X⟧`. -/
def congPhi (K : ℕ) (φ ψ : PowerSeries ℚ) : Prop :=
  localSeries K φ ∧ localSeries K ψ ∧
    ∃ θ : PowerSeries ℚ, localSeries K θ ∧ φ - ψ = phiK K * θ

/-- The formal power series `q^a = (1 + X)^a = ∑_{n≥0} Ring.choose a n · X^n`. -/
noncomputable def qPow (a : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => Ring.choose a n

/-- The quadratic Gauss sum `G_K = ∑_{r=0}^{K-1} q^{r²}` in `ℚ⟦X⟧`. -/
noncomputable def gaussSum (K : ℕ) : PowerSeries ℚ :=
  ∑ r ∈ Finset.range K, qPow ((r : ℚ) ^ 2)

/-- Fractional part `{x} = x - ⌊x⌋` on `ℚ`. -/
def fracPart (x : ℚ) : ℚ := x - (⌊x⌋ : ℚ)

/-- Symbolic Bernoulli integral `∫_{a+B}^{b+B} p(z) dz`. -/
noncomputable def bInt (a b : ℚ) (p : Polynomial ℚ) : ℚ :=
  ∑ k ∈ Finset.range (p.natDegree + 1),
    p.coeff k / ((k : ℚ) + 1) *
      ((Polynomial.bernoulli (k + 1)).eval b - (Polynomial.bernoulli (k + 1)).eval a)

/-- Polynomial giving the `X^n`-coefficient of `q^{f(z)}`. -/
noncomputable def qPowPoly (f : Polynomial ℚ) (n : ℕ) : Polynomial ℚ :=
  (descPochhammer ℚ n).comp f * Polynomial.C ((n.factorial : ℚ)⁻¹)

/-- Symbolic Bernoulli integral `∫_{a+B}^{b+B} q^{f(z)} dz` in `ℚ⟦X⟧`. -/
noncomputable def bIntQ (a b : ℚ) (f : Polynomial ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => bInt a b (qPowPoly f n)

/-- Interval symbolic integral `∫_{[α, β]} q^{f(z)} dz = ∫_{{-α}+B}^{1-{β}+B} q^{f(z)} dz`. -/
noncomputable def bIntInterval (α β : ℚ) (f : Polynomial ℚ) : PowerSeries ℚ :=
  bIntQ (fracPart (-α)) (1 - fracPart β) f

/-- Lattice-point sum `S_K([α, β]) = ∑_{z ∈ [Kα, Kβ] ∩ ℤ} q^{f(z)}`. -/
noncomputable def latticeSum (K : ℕ) (α β : ℚ) (f : Polynomial ℚ) : PowerSeries ℚ :=
  ∑ z ∈ Finset.Icc ⌈(K : ℚ) * α⌉ ⌊(K : ℚ) * β⌋, qPow (f.eval (z : ℚ))

/-- Quadratic polynomial `a z² + b z + c` over `ℚ`. -/
noncomputable def quadPoly (a b c : ℚ) : Polynomial ℚ :=
  Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c

theorem main :
    /- (1) Parent Lemma 2.1 verbatim -/
    (∀ (p : ℕ) [Fact p.Prime] (a : ℚ) (n : ℕ),
      ¬ p ∣ a.den → ¬ p ∣ (Ring.choose a n).den) ∧
    /- (2) Lemma P(z, ℤ_{(K)}) characterization -/
    (∀ (K : ℕ) [Fact K.Prime] (p : Polynomial ℚ),
      ((∀ z : ℤ, isLocalInt K (p.eval (z : ℚ))) ↔
        ∀ r : ℕ, isLocalInt K ((fwdDiff (1 : ℤ))^[r] (fun z : ℤ => p.eval (z : ℚ)) 0)) ∧
      ((∀ z : ℤ, isLocalInt K (p.eval (z : ℚ))) ↔
        ∃ c : ℕ → ℚ, (∀ r : ℕ, isLocalInt K (c r)) ∧
          ∀ x : ℚ, p.eval x =
            ∑ r ∈ Finset.range (p.natDegree + 1), c r * Ring.choose x r)) ∧
    /- (3) Formal q-powers and cyclotomic congruence mod Φ_K -/
    (qPow 0 = 1 ∧
      (∀ a b : ℚ, qPow (a + b) = qPow a * qPow b) ∧
      (∀ m : ℕ, qPow (m : ℚ) = (1 + PowerSeries.X) ^ m) ∧
      (∀ (K : ℕ) [Fact K.Prime], Odd K →
        (∀ a : ℚ, isLocalInt K a → localSeries K (qPow a)) ∧
        (∀ a b : ℚ, isLocalInt K a → isLocalInt K b →
          (congPhi K (qPow a) (qPow b) ↔ localCong K a b)))) ∧
    /- (4) Linear sums and generalized quadratic Gauss sums mod Φ_K -/
    (∀ (K : ℕ) [Fact K.Prime], Odd K →
      (∀ a : ℚ, isLocalInt K a →
        (localCong K a 0 →
          congPhi K (∑ z ∈ Finset.range K, qPow (a * (z : ℚ))) (K : PowerSeries ℚ)) ∧
        (¬ localCong K a 0 →
          congPhi K (∑ z ∈ Finset.range K, qPow (a * (z : ℚ))) 0)) ∧
      (∀ a b c : ℚ, isLocalInt K a → isLocalInt K b → isLocalInt K c → ¬ localCong K a 0 →
        congPhi K (bIntQ 0 (K : ℚ) (quadPoly a b c))
          (((legendreSym K (a.num * (a.den : ℤ)) : ℚ) •
            qPow (c - b ^ 2 / (4 * a))) * gaussSum K))) ∧
    /- (5) Symbolic Bernoulli integral and 1D carry-over -/
    ((∀ (a b : ℤ) (p : Polynomial ℚ), a < b →
        bInt (a : ℚ) (b : ℚ) p = ∑ z ∈ Finset.Ico a b, p.eval (z : ℚ)) ∧
      (∀ (n : ℕ) (x : ℚ),
        bInt 0 x (descPochhammer ℚ n * Polynomial.C ((n.factorial : ℚ)⁻¹)) =
          Ring.choose x (n + 1)) ∧
      (∀ (K : ℕ) [Fact K.Prime], Odd K →
        ∀ (f : Polynomial ℚ) (a b : ℚ),
          (∀ i : ℕ, isLocalInt K (f.coeff i)) → isLocalInt K a → isLocalInt K b →
          localSeries K (bIntQ a b f) ∧
          (localCong K a b →
            congPhi K (bIntQ a b f) (((b - a) / (K : ℚ)) • bIntQ 0 (K : ℚ) f)))) ∧
    /- (6) Bernoulli multiplication and reverse multiplication -/
    (∀ (m n : ℕ) (x : ℚ), 1 ≤ m →
      (∑ r ∈ Finset.range m, (Polynomial.bernoulli n).eval (x + (r : ℚ) / (m : ℚ)) =
        (m : ℚ) ^ (1 - (n : ℤ)) * (Polynomial.bernoulli n).eval ((m : ℚ) * x)) ∧
      (∑ r ∈ Finset.range m, (Polynomial.bernoulli n).eval (x - (r : ℚ) / (m : ℚ)) =
        (-1 : ℚ) ^ n * (m : ℚ) ^ (1 - (n : ℤ)) *
          (Polynomial.bernoulli n).eval ((m : ℚ) * (1 - x)))) ∧
    /- (7) 1D Quantum Pick's Theorem (thm:1dqpt) and concatenation additivity -/
    (∀ (α β a b c : ℚ), α < β → a ≠ 0 →
      ∀ (K : ℕ) [Fact K.Prime], Odd K →
        isLocalInt K α → isLocalInt K β →
        isLocalInt K a → isLocalInt K b → isLocalInt K c →
        ¬ localCong K a 0 →
        localSeries K (latticeSum K α β (quadPoly a b c)) ∧
        congPhi K (latticeSum K α β (quadPoly a b c))
          (bIntInterval ((K : ℚ) * α) ((K : ℚ) * β) (quadPoly a b c) +
            (((β - α) * (legendreSym K (a.num * (a.den : ℤ)) : ℚ)) •
              qPow (c - b ^ 2 / (4 * a))) * gaussSum K)) ∧
    (∀ (α β : ℚ) (f : Polynomial ℚ) (K₁ K₂ : ℕ),
      K₁ % (α.den.lcm β.den) = K₂ % (α.den.lcm β.den) →
      bIntInterval ((K₁ : ℚ) * α) ((K₁ : ℚ) * β) f =
        bIntInterval ((K₂ : ℚ) * α) ((K₂ : ℚ) * β) f) ∧
    (∀ (α β γ : ℚ) (f : Polynomial ℚ) (K : ℕ) [Fact K.Prime], Odd K →
      α < β → β < γ → isLocalInt K α → isLocalInt K β → isLocalInt K γ →
      (∀ i : ℕ, isLocalInt K (f.coeff i)) →
      bIntInterval ((K : ℚ) * α) ((K : ℚ) * β) f +
          bIntInterval ((K : ℚ) * β) ((K : ℚ) * γ) f =
        bIntInterval ((K : ℚ) * α) ((K : ℚ) * γ) f +
          (if ((K : ℚ) * β).den = 1 then qPow (f.eval 0) else 0) ∧
      congPhi K (latticeSum K α β f + latticeSum K β γ f)
        (latticeSum K α γ f +
          (if ((K : ℚ) * β).den = 1 then qPow (f.eval 0) else 0))) := by
  sorry

end OMA.S_arxiv_2610_15234_c2
