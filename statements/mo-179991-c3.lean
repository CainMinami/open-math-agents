-- corrects: mo-179991-c2
import Mathlib

/-!
# Axiomatic q-information, q-deformed FEI, entropy characterizations, and q → 1 limit

Source: https://mathoverflow.net/questions/179991

This correction builds on the binary functional-equation characterization of Tsallis
and Rényi entropies in `mo-179991-c2` and supplies the mathematical parts of the
source question that `mo-179991-c2` omitted:
1. An axiomatic characterization of event $q$-information $I_q(p) = \ln_q(1/p)$
   (for $q \neq 1$, and $I_1(p) = \ln(1/p)$ for $q = 1$) from the deformed product rule
   and unit infinitesimal normalization at $p = 1$, together with the $q$-logarithm
   and $q$-exponential Cauchy problem $e_q' = e_q^q$, $e_q(0) = 1$ and the identity
   $R_q = \ln \circ e_q \circ S_q$.
2. Derivation of the $q$-branching (recursivity) axiom and the $q$-deformed
   fundamental equation of information $\mathrm{FEI}_q$ from the axioms of $I_q$ via
   expected event information, together with the full $n$-ary uniqueness
   characterizations of Tsallis and Rényi entropies for all $q \neq 1$ (in addition to
   the binary characterizations from `mo-179991-c2`).
3. The $q \to 1$ limits recovering $\ln$, classical event information, Shannon
   entropy $S$, and the classical fundamental equation of information $\mathrm{FEI}$
   on $D = \{(x, y) \mid x \in [0, 1),\, y \in [0, 1),\, x + y \le 1\}$ from both
   the Tsallis and Rényi forms of $\mathrm{FEI}_q$.

As noted in `mo-179991-c2`, we use $\ln_q(x) = (x^{1-q} - 1)/(1 - q)$ (denominator
$1 - q$), which is the convention consistent with the source post's product rule,
$q$-exponential ODE, and Shannon limit. For $q \le 0$, probability cells are taken
strictly positive.
-/

namespace OMA.S_mo_179991_c3

open Filter

noncomputable def qLog (q x : ℝ) : ℝ := (x ^ (1 - q) - 1) / (1 - q)

noncomputable def qExp (q u : ℝ) : ℝ := (1 + (1 - q) * u) ^ (1 / (1 - q))

noncomputable def qInformation (q p : ℝ) : ℝ := (p ^ (q - 1) - 1) / (1 - q)

noncomputable def powerSum (q x : ℝ) : ℝ := x ^ q + (1 - x) ^ q

noncomputable def tsallis (q x : ℝ) : ℝ := (powerSum q x - 1) / (1 - q)

noncomputable def renyi (q x : ℝ) : ℝ := Real.log (powerSum q x) / (1 - q)

noncomputable def shannon (x : ℝ) : ℝ :=
  x * Real.log (1 / x) + (1 - x) * Real.log (1 / (1 - x))

noncomputable def tsallisN (q : ℝ) {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  ((∑ i, p i ^ q) - 1) / (1 - q)

noncomputable def renyiN (q : ℝ) {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  Real.log (∑ i, p i ^ q) / (1 - q)

noncomputable def shannonN {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  ∑ i, p i * Real.log (1 / p i)

def cell (q x : ℝ) : Prop := 0 ≤ x ∧ (0 < q ∨ 0 < x)

def binary (q x : ℝ) : Prop := cell q x ∧ cell q (1 - x)

def probDist (q : ℝ) {n : ℕ} (p : Fin n → ℝ) : Prop :=
  (∀ i, cell q (p i)) ∧ (∑ i, p i) = 1

/-- Axioms for event $q$-information $I : (0, 1] \to \mathbb{R}$: the $q$-deformed
product rule for independent events and unit slope at certainty ($p = 1$). -/
def isQEventInformation (q : ℝ) (I : ℝ → ℝ) : Prop :=
  (∀ p r, 0 < p → p ≤ 1 → 0 < r → r ≤ 1 →
    I (p * r) = I p + I r + (1 - q) * I p * I r) ∧
  HasDerivWithinAt I (-1) (Set.Ioc 0 1) 1

/-- Expected event information of a finite distribution, avoiding evaluation at $0$. -/
noncomputable def expectedInfo (I : ℝ → ℝ) {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  ∑ i, if p i = 0 then 0 else p i * I (p i)

/-- Merge the first two cells of an $(n+2)$-outcome distribution into one cell. -/
def mergeFirst {n : ℕ} (p : Fin (n + 2) → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons (p 0 + p 1) (fun i => p i.succ.succ)

/-- Symmetry and $q$-branching (recursivity) axioms for an $n$-ary entropy family. -/
def isQBranching (q : ℝ) (H : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ) : Prop :=
  (∀ {n : ℕ} (p : Fin n → ℝ) (σ : Equiv.Perm (Fin n)),
    probDist q p → H (p ∘ σ) = H p) ∧
  (∀ {n : ℕ} (p : Fin (n + 2) → ℝ),
    probDist q p → 0 < p 0 + p 1 →
    H p = H (mergeFirst p) + (p 0 + p 1) ^ q * H ![p 0 / (p 0 + p 1), p 1 / (p 0 + p 1)])

/-- Full axiomatic $q$-entropy: symmetry, $q$-branching, and fair-coin calibration. -/
def isQEntropy (q : ℝ) (H : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ) : Prop :=
  isQBranching q H ∧ H ![1 / 2, 1 / 2] = qInformation q (1 / 2)

/-- The $q$-deformed fundamental equation of information ($\mathrm{FEI}_q$).
For $q = 1$, this is the classical FEI on $D = \{(x, y) \mid x, y \in [0, 1),\, x + y \le 1\}$. -/
def fei (q : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x y, cell q x → cell q y → x < 1 → y < 1 → cell q (1 - x - y) →
    f x + (1 - x) ^ q * f (y / (1 - x)) =
    f y + (1 - y) ^ q * f (x / (1 - y))

def informationFunction (q : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ x, binary q x → f x = f (1 - x)) ∧
  f (1 / 2) = qInformation q (1 / 2) ∧
  fei q f

noncomputable def qTransform (q y : ℝ) : ℝ :=
  (Real.exp ((1 - q) * y) - 1) / (1 - q)

noncomputable def transform (q : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  qTransform q (f x)

theorem main :
    (∀ q : ℝ, q ≠ 1 →
      (∀ p r : ℝ, 0 < p → 0 < r →
        qInformation q (p * r) = qInformation q p + qInformation q r +
          (1 - q) * qInformation q p * qInformation q r) ∧
      (∀ p : ℝ, 0 < p → qInformation q p = qLog q (1 / p)) ∧
      (qExp q 0 = 1 ∧
        (∀ u : ℝ, 0 < 1 + (1 - q) * u →
          HasDerivAt (qExp q) ((qExp q u) ^ q) u ∧ qLog q (qExp q u) = u) ∧
        (∀ x : ℝ, 0 < x → qExp q (qLog q x) = x)) ∧
      (∀ I : ℝ → ℝ, isQEventInformation q I ↔
        ∀ p, 0 < p → p ≤ 1 → I p = qInformation q p) ∧
      (∀ x : ℝ, 0 < x → x < 1 →
        tsallis q x = x * qInformation q x + (1 - x) * qInformation q (1 - x)) ∧
      (∀ x : ℝ, binary q x → renyi q x = Real.log (qExp q (tsallis q x))) ∧
      (∀ {n : ℕ} (p : Fin n → ℝ), probDist q p →
        renyiN q p = Real.log (qExp q (tsallisN q p))) ∧
      (∀ f : ℝ → ℝ, informationFunction q f ↔
        ∀ x, binary q x → f x = tsallis q x) ∧
      (∀ f : ℝ → ℝ, informationFunction q (transform q f) ↔
        ∀ x, binary q x → f x = renyi q x) ∧
      (∀ H : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ, isQEntropy q H ↔
        ∀ {n : ℕ} (p : Fin n → ℝ), probDist q p → H p = tsallisN q p) ∧
      (∀ H : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ, isQEntropy q (fun {_} p => qTransform q (H p)) ↔
        ∀ {n : ℕ} (p : Fin n → ℝ), probDist q p → H p = renyiN q p)) ∧
    (∀ I : ℝ → ℝ, isQEventInformation 1 I ↔
      ∀ p, 0 < p → p ≤ 1 → I p = Real.log (1 / p)) ∧
    (∀ q : ℝ, ∀ I : ℝ → ℝ, isQEventInformation q I → isQBranching q (expectedInfo I)) ∧
    (∀ q : ℝ, ∀ H : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ, isQBranching q H →
      (∀ x, binary q x → H ![x, 1 - x] = H ![1 - x, x]) ∧
      fei q (fun x => H ![x, 1 - x])) ∧
    (∀ x : ℝ, 0 < x →
      Tendsto (fun q => qLog q x) (nhdsWithin 1 {1}ᶜ) (nhds (Real.log x)) ∧
      Tendsto (fun q => qInformation q x) (nhdsWithin 1 {1}ᶜ) (nhds (Real.log (1 / x)))) ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      Tendsto (fun q => tsallis q x) (nhdsWithin 1 {1}ᶜ) (nhds (shannon x)) ∧
      Tendsto (fun q => renyi q x) (nhdsWithin 1 {1}ᶜ) (nhds (shannon x))) ∧
    (∀ {n : ℕ} (p : Fin n → ℝ), probDist 1 p →
      Tendsto (fun q => tsallisN q p) (nhdsWithin 1 {1}ᶜ) (nhds (shannonN p)) ∧
      Tendsto (fun q => renyiN q p) (nhdsWithin 1 {1}ᶜ) (nhds (shannonN p))) ∧
    (∀ (f : ℝ → ℝ → ℝ) (f₁ : ℝ → ℝ),
      (∀ x, 0 ≤ x → x ≤ 1 → Tendsto (fun q => f q x) (nhdsWithin 1 {1}ᶜ) (nhds (f₁ x))) →
      ((∀ᶠ q in nhdsWithin 1 {1}ᶜ, fei q (f q)) → fei 1 f₁) ∧
      ((∀ᶠ q in nhdsWithin 1 {1}ᶜ, fei q (transform q (f q))) → fei 1 f₁)) ∧
    (fei 1 shannon ∧
      (∀ x, 0 ≤ x → x ≤ 1 → shannon x = shannon (1 - x)) ∧
      shannon 0 = 0 ∧ shannon 1 = 0 ∧ shannon (1 / 2) = Real.log 2) := by
  sorry

end OMA.S_mo_179991_c3
