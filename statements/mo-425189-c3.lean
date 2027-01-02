-- corrects: mo-425189-c2
import Mathlib

/-!
Source: https://mathoverflow.net/questions/425189/a-path-with-zero-increments-and-positive-area

The correction to mo-425189-c2 gives the signed area on every subinterval,
constructs the limiting planar step-two rough path, and proves convergence
in the inhomogeneous p-variation topology for 2 < p < 3. It also shows
that an ordinary path with zero increments has zero signed area.
The critical-exponent obstruction uses the half-turn partitions from mo-425189-c2.

We use planar coordinates (d, a) for a step-two increment. Its level zero
is 1, level one is d, and level two is d ⊗ d / 2 plus the antisymmetric
matrix with upper-right entry a and lower-left entry -a.
The norm on level one is the max norm. For fixed p, the variation tests
use unrooted sums of powers. Testing the area coordinate gives the same
topology as testing the full second tensor: the difference of the symmetric
parts is bounded by a constant times the first-level difference times
the sum of the two first-level norms, and Hölder's inequality applies
on each partition. The area coordinate is a linear projection of level two.
-/

namespace OMA.S_mo_425189_c3
open Real Filter
noncomputable section

def X (n : ℕ) (t : ℝ) : ℝ × ℝ :=
  (cos ((n : ℝ)^2 * t) / n, sin ((n : ℝ)^2 * t) / n)

def cross (v w : ℝ × ℝ) : ℝ := v.1 * w.2 - v.2 * w.1

def area (f : ℝ → ℝ × ℝ) (s t : ℝ) : ℝ :=
  (∫ u in s..t, cross (f u - f s)
    (deriv (fun v => (f v).1) u, deriv (fun v => (f v).2) u)) / 2

structure StepTwo where
  inc : ℝ → ℝ → ℝ × ℝ
  signedArea : ℝ → ℝ → ℝ

def lift (f : ℝ → ℝ × ℝ) : StepTwo := ⟨fun s t => f t - f s, area f⟩

def pureArea : StepTwo := ⟨fun _ _ => 0, fun s t => (t - s) / 2⟩

def timeTriangle : Set (ℝ × ℝ) :=
  {st | 0 ≤ st.1 ∧ st.1 ≤ st.2 ∧ st.2 ≤ 2 * π}

def Partition (m : ℕ) (τ : ℕ → ℝ) : Prop :=
  τ 0 = 0 ∧ τ m = 2 * π ∧ StrictMonoOn τ (Set.Iic m)

def firstSum (p : ℝ) (F G : StepTwo) (m : ℕ) (τ : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range m, ‖F.inc (τ i) (τ (i + 1)) - G.inc (τ i) (τ (i + 1))‖ ^ p

def areaSum (p : ℝ) (F G : StepTwo) (m : ℕ) (τ : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range m,
    |F.signedArea (τ i) (τ (i + 1)) - G.signedArea (τ i) (τ (i + 1))| ^ (p / 2)

def zeroLift : StepTwo := ⟨fun _ _ => 0, fun _ _ => 0⟩

def IsStepTwo (p : ℝ) (F : StepTwo) : Prop :=
  ContinuousOn (fun st : ℝ × ℝ => (F.inc st.1 st.2, F.signedArea st.1 st.2))
    timeTriangle ∧
  (∀ t ∈ Set.Icc 0 (2 * π), F.inc t t = 0 ∧ F.signedArea t t = 0) ∧
  (∀ s u t : ℝ, 0 ≤ s → s ≤ u → u ≤ t → t ≤ 2 * π →
    F.inc s t = F.inc s u + F.inc u t ∧
    F.signedArea s t = F.signedArea s u + F.signedArea u t +
      cross (F.inc s u) (F.inc u t) / 2) ∧
  ∃ C : ℝ, ∀ m τ, Partition m τ →
    firstSum p F zeroLift m τ ≤ C ∧ areaSum p F zeroLift m τ ≤ C

def ConvergesInVariation (p : ℝ) (F : ℕ → StepTwo) (G : StepTwo) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ m τ, Partition m τ →
    firstSum p (F n) G m τ < ε ∧ areaSum p (F n) G m τ < ε

theorem main :
    (∀ f : ℝ → ℝ × ℝ, (∀ s t, (s, t) ∈ timeTriangle → (lift f).inc s t = 0) →
      ∃ c : ℝ × ℝ, (∀ t ∈ Set.Icc 0 (2 * π), f t = c) ∧
        ∀ s t, (s, t) ∈ timeTriangle → (lift f).signedArea s t = 0) ∧
    lift (fun _ => 0) = zeroLift ∧
    (∀ n : ℕ, n ≠ 0 → ∀ s t, (s, t) ∈ timeTriangle →
      (lift (X n)).signedArea s t =
        ((t - s) - sin ((n : ℝ)^2 * (t - s)) / (n : ℝ)^2) / 2) ∧
    (∀ n : ℕ, n ≠ 0 → (lift (X n)).signedArea 0 (2 * π) = π) ∧
    (∀ s t, (s, t) ∈ timeTriangle → pureArea.inc s t = 0 ∧
      pureArea.signedArea s t = (t - s) / 2 ∧
      (0 < pureArea.signedArea s t ↔ s < t)) ∧
    pureArea.signedArea 0 (2 * π) = π ∧
    (∀ p : ℝ, 2 ≤ p → IsStepTwo p pureArea ∧
      ∀ n : ℕ, n ≠ 0 → IsStepTwo p (lift (X n))) ∧
    (∀ p : ℝ, 2 < p → p < 3 → ConvergesInVariation p (fun n => lift (X n)) pureArea) ∧
    ¬ ConvergesInVariation 2 (fun n => lift (X n)) pureArea := by sorry

end
end OMA.S_mo_425189_c3
