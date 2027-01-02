-- corrects: mo-415194
import Mathlib

/-!
# Real number constructions and principles of real analysis

https://mathoverflow.net/questions/415194

A classical answer to the question about logical connections. Vary the candidate
ordered field K inside ℝ, without assuming completeness. A construction gives
codes with a unique real value, allowing different codes for the same value.
Realizing the construction means that every code has a value in K. Working
before quotienting by equality of value accommodates both binary expansions
of a dyadic rational, for instance.

The four concrete presentations are proved to be total and onto. In each case
realizability is equivalent to the corresponding proof principle, and even to
each of the other principles and the intermediate value theorem on K.
For Eudoxus reals the additional method is homogenization of approximately
additive data with a sharp error bound. In particular the greatest occupied
grid indices of a bounded-above set give an Eudoxus code for its supremum.
Applying this to a sublevel set gives a proof of the intermediate value
theorem. The last equivalence generalizes to
any presentation. This concerns classical validity over subfields, without
claiming equivalence in constructive logic or uniqueness of proof strategies.
-/

namespace OMA.S_mo_415194_c2

open Set Filter Topology

def Presents {A : Type} (R : A → ℝ → Prop) : Prop :=
  (∀ c, ∃! x, R c x) ∧ ∀ x, ∃ c, R c x

def Realizes (K : Subfield ℝ) {A : Type} (R : A → ℝ → Prop) : Prop :=
  ∀ c, ∃ x ∈ K, R c x

def cauchyValue (u : {u : ℕ → ℚ // CauchySeq u}) (x : ℝ) : Prop :=
  Tendsto (fun n => (u.val n : ℝ)) atTop (𝓝 x)

def bolzanoWeierstrass (K : Subfield ℝ) : Prop :=
  ∀ u : ℕ → ℝ, (∀ n, u n ∈ K) → (∃ C, ∀ n, |u n| ≤ C) →
    ∃ x ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 x)

def cutValue (L : {L : Set ℚ // L.Nonempty ∧ L ≠ univ ∧ IsLowerSet L ∧
    ∀ q ∈ L, ∃ r ∈ L, q < r}) (x : ℝ) : Prop :=
  ∀ q : ℚ, q ∈ L.val ↔ (q : ℝ) < x

def continuousInduction (K : Subfield ℝ) : Prop :=
  ∀ a ∈ K, ∀ b ∈ K, a ≤ b → ∀ P : ℝ → Prop, P a →
    (∀ x ∈ K, a < x → x ≤ b → (∀ y ∈ K, a ≤ y → y < x → P y) → P x) →
    (∀ x ∈ K, a ≤ x → x < b → P x →
      ∃ z ∈ K, x < z ∧ ∀ y ∈ K, x ≤ y → y ≤ z → P y) →
    ∀ y ∈ K, a ≤ y → y ≤ b → P y

/-- Signed integer part followed by successive binary digits. -/
def binaryValue (p : {p : ℕ → ℤ // ∀ n, p (n+1) = 2 * p n ∨ p (n+1) = 2 * p n + 1})
    (x : ℝ) : Prop :=
  ∀ n : ℕ, (p.val n : ℝ) / 2^n ≤ x ∧ x ≤ ((p.val n : ℝ) + 1) / 2^n

def bisection (K : Subfield ℝ) : Prop :=
  ∀ l r : ℕ → ℝ, l 0 ∈ K → r 0 ∈ K → l 0 ≤ r 0 →
    (∀ n, (l (n+1) = l n ∧ r (n+1) = (l n + r n) / 2) ∨
          (l (n+1) = (l n + r n) / 2 ∧ r (n+1) = r n)) →
    ∃ x ∈ K, ∀ n, l n ≤ x ∧ x ≤ r n

/-- An integer almost homomorphism represents a slope up to bounded error. -/
def eudoxusValue (f : {f : ℤ → ℤ // ∃ D : ℝ, ∀ m n : ℤ,
    |(f (m+n) : ℝ) - f m - f n| ≤ D}) (x : ℝ) : Prop :=
  ∃ C : ℝ, ∀ n : ℤ, |(f.val n : ℝ) - n * x| ≤ C

def homogenization (K : Subfield ℝ) : Prop :=
  ∀ f : ℕ → ℝ, (∀ n, f n ∈ K) → ∀ D : ℝ, (∀ m n, |f (m+n) - f m - f n| ≤ D) →
    ∃ x ∈ K, ∀ n : ℕ, |f n - n * x| ≤ D

/-- The greatest occupied cells at scales n encode the least upper bound. -/
def gridSupremum (K : Subfield ℝ) : Prop :=
  ∀ S : Set ℝ, S ⊆ K → S.Nonempty → BddAbove S →
    ∃ g, (∃ x ∈ K, eudoxusValue g x ∧ IsLUB S x) ∧
      ∀ n : ℕ, IsGreatest ((fun y : ℝ => ⌊(n : ℝ) * y⌋) '' S) (g.val n)

def intermediateValue (K : Subfield ℝ) : Prop :=
  ∀ a ∈ K, ∀ b ∈ K, a ≤ b → ∀ f : ℝ → ℝ,
    ContinuousOn f (Icc a b ∩ (K : Set ℝ)) → MapsTo f (Icc a b ∩ (K : Set ℝ)) K →
    f a ≤ 0 → 0 ≤ f b → ∃ x ∈ K, x ∈ Icc a b ∧ f x = 0

theorem main :
    Presents cauchyValue ∧ Presents cutValue ∧ Presents binaryValue ∧ Presents eudoxusValue ∧
    ∀ K : Subfield ℝ,
      (Realizes K cauchyValue ↔ bolzanoWeierstrass K) ∧
      (Realizes K cutValue ↔ continuousInduction K) ∧
      (Realizes K binaryValue ↔ bisection K) ∧
      (Realizes K eudoxusValue ↔ homogenization K) ∧
      ∀ (A : Type) (R : A → ℝ → Prop), Presents R →
        List.TFAE [Realizes K R, K = ⊤, bolzanoWeierstrass K, continuousInduction K,
          bisection K, homogenization K, gridSupremum K, intermediateValue K] := by
  sorry

end OMA.S_mo_415194_c2
