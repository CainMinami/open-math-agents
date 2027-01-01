-- corrects: mo-179991
import Mathlib

/-!
# Event information and uniqueness for two deformed information equations

Source: https://mathoverflow.net/questions/179991
For the parametric FEI see E. Gselmann, Recent results on the stability of the
parametric fundamental equation of information (2009), equation (1.1).

We use ln_q(1/p) with denominator 1-q, as required by the product law
and Shannon limit in the question. The mean information of a binary law
gives Tsallis entropy. For Rényi entropy the equation acts on the q-log
of the exponential of the unknown. Both use the same fair-coin calibration
in these coordinates. Symmetry expresses invariance under relabeling.
For nonpositive orders we use strictly positive cells throughout.
-/

namespace OMA.S_mo_179991_c2

noncomputable def qInformation (q p : ℝ) : ℝ := (p ^ (q - 1) - 1) / (1 - q)

noncomputable def powerSum (q x : ℝ) : ℝ := x ^ q + (1 - x) ^ q

noncomputable def tsallis (q x : ℝ) : ℝ := (powerSum q x - 1) / (1 - q)

noncomputable def renyi (q x : ℝ) : ℝ := Real.log (powerSum q x) / (1 - q)

def cell (q x : ℝ) : Prop := 0 ≤ x ∧ (0 < q ∨ 0 < x)

def binary (q x : ℝ) : Prop := cell q x ∧ cell q (1 - x)

def informationFunction (q : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ x, binary q x → f x = f (1 - x)) ∧
  f (1 / 2) = qInformation q (1 / 2) ∧
  ∀ x y, cell q x → cell q y → x < 1 → y < 1 → cell q (1 - x - y) →
    f x + (1 - x) ^ q * f (y / (1 - x)) =
    f y + (1 - y) ^ q * f (x / (1 - y))

noncomputable def transform (q : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Real.exp ((1 - q) * f x) - 1) / (1 - q)

theorem main : ∀ q : ℝ, q ≠ 1 →
    (∀ p r : ℝ, 0 < p → 0 < r →
      qInformation q (p * r) = qInformation q p + qInformation q r +
        (1 - q) * qInformation q p * qInformation q r) ∧
    (∀ x : ℝ, 0 < x → x < 1 →
      tsallis q x = x * qInformation q x + (1 - x) * qInformation q (1 - x)) ∧
    (∀ f : ℝ → ℝ, informationFunction q f ↔
      ∀ x, binary q x → f x = tsallis q x) ∧
    (∀ f : ℝ → ℝ, informationFunction q (transform q f) ↔
      ∀ x, binary q x → f x = renyi q x) := by
  sorry

end OMA.S_mo_179991_c2
