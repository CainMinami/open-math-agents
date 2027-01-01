-- corrects: mo-201745
import Mathlib

/-!
# A static criterion for balanced bounded transport
James Propp, https://mathoverflow.net/questions/201745

We use the sup norm on finite-dimensional real space. Changing to Euclidean
balls only changes the common radius by a dimension-dependent factor.
A zero pair is padding, so the nonzero pairs form the countable decomposition.
For positive equal masses equality of first moments is equality of barycentres.

For any positive error budget, add positive measures to the two endpoints
with combined mass below the budget. The criterion then uses one common
auxiliary measure. Each enlarged endpoint, taken with
the same finite multiplicity, must admit ordinary bounded displacement to this
measure, without any barycentre constraint. Adding it to both endpoints must
allow a single balanced move. The number of comparisons is fixed, independently
of the multiplicity. All three comparisons involve only the endpoints and
one auxiliary measure. Total variation can be infinite.
-/

namespace OMA.S_mo_201745_c2

open MeasureTheory Set
open scoped ENNReal

abbrev Space (n : ℕ) := Fin n → ℝ
abbrev Mass (n : ℕ) := Measure (Space n)

noncomputable def moment {n : ℕ} (p : Mass n) : Space n := ∫ x, x ∂p

def near {n : ℕ} (p : Mass n) (c : Space n) (r : ℝ) : Prop :=
  ∀ᵐ x ∂p, dist x c ≤ r

def packet {n : ℕ} (balanced : Bool) (r : ℝ) (c : Space n) (p q : Mass n) : Prop :=
  p univ < ∞ ∧ p univ = q univ ∧ near p c r ∧ near q c r ∧
    (balanced = true → moment p = moment q)

def move {n : ℕ} (balanced : Bool) (μ ν : Mass n) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ (c : ℕ → Space n) (p q : ℕ → Mass n),
    Measure.sum p = μ ∧ Measure.sum q = ν ∧ ∀ i, packet balanced r (c i) (p i) (q i)

def step {n : ℕ} (μ ν : Mass n) : Prop :=
  SigmaFinite μ ∧ SigmaFinite ν ∧ move true μ ν

noncomputable def tv {n : ℕ} (μ ν : Mass n) : ℝ≥0∞ :=
  (μ - ν) univ + (ν - μ) univ

def closedTransport {n : ℕ} (μ ν : Mass n) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ a b : Mass n, SigmaFinite a ∧ SigmaFinite b ∧
    Relation.ReflTransGen step a b ∧ tv μ a + tv ν b < ε

def certificate {n : ℕ} (a b : Mass n) : Prop :=
  ∃ (ρ : Mass n) (k : ℕ), SigmaFinite ρ ∧ 0 < k ∧
    move false (k • a) ρ ∧ move false (k • b) ρ ∧ move true (a + ρ) (b + ρ)

theorem main : ∀ (n : ℕ) (μ ν : Mass n), SigmaFinite μ → SigmaFinite ν →
    (closedTransport μ ν ↔
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ α β : Mass n, α univ + β univ < ε ∧
        certificate (μ + α) (ν + β)) := by sorry

end OMA.S_mo_201745_c2
