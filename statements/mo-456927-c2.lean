-- corrects: mo-456927
import Mathlib

/-!
MathOverflow 456927, compact boundaryless case, rank two.
We use the global coordinate frame on the cover of ℝ³/ℤ³. Smooth periodic
components are exactly smooth tensor fields on this quotient. There is no
boundary condition on a closed manifold. The metric may have variable curvature.
Following the obstruction in the discussion, we ask for a nonzero kernel element
for every such metric. Curl is written before applying the Hodge star on the
alternating pair, an invertible pointwise map from two-forms to one-forms.
-/

namespace OMA.S_mo_456927_c2

noncomputable section

abbrev Idx := Fin 3
abbrev Cover := Idx → ℝ
abbrev Field := Idx → Idx → Cover → ℝ

def SmoothSym (u : Field) : Prop :=
  (∀ i j, ContDiff ℝ ⊤ (u i j)) ∧
  (∀ i j x (n : Idx → ℤ), u i j (x + fun k => (n k : ℝ)) = u i j x) ∧
  ∀ i j, u i j = u j i

structure Metric where
  g : Field
  regular : SmoothSym g
  positive : ∀ x (v : Cover), v ≠ 0 →
    0 < ∑ i, ∑ j, g i j x * v i * v j
  inv : Field
  inverse : ∀ x j l, ∑ k, g k j x * inv k l x = if l = j then 1 else 0

def partialD (a : Idx) (f : Cover → ℝ) (x : Cover) : ℝ :=
  fderiv ℝ f x (Pi.single a 1)

def lowerGamma (m : Metric) (a i l : Idx) (x : Cover) : ℝ :=
  (partialD a (m.g i l) x + partialD i (m.g a l) x - partialD l (m.g a i) x) / 2

def gamma (m : Metric) (a i k : Idx) (x : Cover) : ℝ :=
  ∑ l, m.inv k l x * lowerGamma m a i l x

def nabla (m : Metric) (u : Field) (a i j : Idx) (x : Cover) : ℝ :=
  partialD a (u i j) x - (∑ k, u k j x * gamma m a i k x)
    - ∑ k, u i k x * gamma m a j k x

def divergence (m : Metric) (u : Field) (i : Idx) (x : Cover) : ℝ :=
  ∑ a, ∑ b, m.inv a b x * nabla m u a i b x

def curlForm (m : Metric) (u : Field) (a b j : Idx) (x : Cover) : ℝ :=
  nabla m u a b j x - nabla m u b a j x

theorem main : ∀ m : Metric, ∃ u : Field, SmoothSym u ∧ u ≠ 0 ∧
    (∀ i x, divergence m u i x = 0) ∧ (∀ a b j x, curlForm m u a b j x = 0) := by
  sorry

end

end OMA.S_mo_456927_c2
