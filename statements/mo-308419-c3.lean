-- corrects: mo-308419-c2
import Mathlib

/-!
Source: https://mathoverflow.net/questions/308419/modular-root-of-1

For a positive modulus, the two roots obtained by swapping a primitive
representation have the same absolute value. Different representations may
yield different absolute values. The first part describes all of them using
the gap q - 2|α|. For odd moduli the gap is odd and the modulus divides the
square of the gap plus four. For even moduli the gap is twice an even
integer and half the modulus divides the square of that integer plus one.
These two families give a modulus-only test at every ratio threshold.
The gap bounds identify the quadratic families that attain equality.

The probability limits and their uniform sampling model are from
mo-308419-c2. The modulus-only classification and sharp gap bounds extend
its criterion for individual primitive representations.
-/

namespace OMA.S_mo_308419_c3
open Filter Finset
open scoped Topology

def root (a b x : ℤ) : Prop :=
  let q := a^2 + b^2;
  -q ≤ 2*x ∧ 2*x < q ∧ Int.ModEq q (x*b) a ∧ Int.ModEq q (x^2) (-1 : ℤ)

noncomputable def ratio (a b x : ℤ) : ℝ :=
  |(x : ℝ)| / Real.sqrt ((a : ℝ)^2 + (b : ℝ)^2)

noncomputable def hits (ε : ℝ) (a : ℕ) : Finset ℕ := by
  classical
  exact (range a).filter fun d => a.Coprime d ∧
    ∃ x : ℤ, root a (a+d : ℕ) x ∧
      ratio a (a+d : ℕ) x < ((a : ℝ)^2 + ((a+d : ℕ) : ℝ)^2)^ε

def occurs (q g : ℤ) : Prop :=
  ∃ a b x : ℤ, a ≠ b ∧ IsCoprime a b ∧ q = a^2 + b^2 ∧
    root a b x ∧ g = q - 2 * |x|

def gapProfile (q g : ℤ) : Prop :=
  0 ≤ g ∧ g ≤ q ∧
    ((q % 2 = 1 ∧ g % 2 = 1 ∧ q ∣ g^2 + 4) ∨
      ∃ m h : ℤ, q = 2*m ∧ g = 2*h ∧ h % 2 = 0 ∧ m ∣ h^2 + 1)

theorem main :
    (∀ q : ℤ, 0 < q →
      (∀ g : ℤ, occurs q g ↔ gapProfile q g) ∧
      (∀ R : ℝ,
        (∃ a b x : ℤ, a ≠ b ∧ IsCoprime a b ∧ q = a^2 + b^2 ∧
          root a b x ∧ R ≤ ratio a b x) ↔
        (∃ g : ℤ, gapProfile q g ∧ 2 * R * Real.sqrt (q : ℝ) ≤ (q : ℝ) - g)) ∧
      (q % 2 = 1 →
        (∀ g : ℤ, occurs q g → q - 4 ≤ g^2) ∧
        ((∃ g : ℤ, occurs q g ∧ g^2 = q - 4) ↔
          ∃ t : ℤ, t % 2 = 1 ∧ q = t^2 + 4)) ∧
      (q % 2 = 0 →
        (∀ g : ℤ, occurs q g → 2*q - 4 ≤ g^2) ∧
        ((∃ g : ℤ, occurs q g ∧ g^2 = 2*q - 4) ↔
          ∃ h : ℤ, h % 2 = 0 ∧ q = 2*(h^2 + 1)))) ∧
    (∀ ε : ℝ, ε ∈ Set.Icc (0 : ℝ) (1/2) →
      let L : ℝ := if ε = 1/2 then 1 else 0
      Tendsto (fun a : ℕ => ((hits ε a).card : ℝ) / a.totient) atTop (𝓝 L) ∧
      Tendsto (fun N : ℕ => (∑ a ∈ Ico 2 N, ((hits ε a).card : ℝ)) /
        (∑ a ∈ Ico 2 N, (a.totient : ℝ))) atTop (𝓝 L)) := by sorry

end OMA.S_mo_308419_c3
