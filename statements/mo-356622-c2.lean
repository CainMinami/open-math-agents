-- corrects: mo-356622
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Pi.Basic

/-!
Hecke operators and the enveloping algebra, https://mathoverflow.net/questions/356622
Credit: @pankajarm
The earlier statement describes convolution and its norm bound, leaving the comparison
with the enveloping algebra open. We treat the discrete two-element Lie group over a
coefficient field K with 2 nonzero, in particular over the complex numbers. Its zero
Lie algebra has scalar enveloping algebra K. The full translation commutant on K²
is diagonalized by the trivial and sign characters, has nonzero zero divisors and
admits no injective additive multiplicative map to K. The two-site graph Laplacian
has eigenvalues 0 and 2 in that basis. This does not treat positive-dimensional groups
or the differential Laplacian.
-/

namespace OMA.S_mo_356622_c2

variable {K : Type} [Field K]

def shift (v : K × K) := (v.2, v.1)

def act (a b : K) (v : K × K) := (a*v.1 + b*v.2, b*v.1 + a*v.2)

def equivariant (T : K × K → K × K) : Prop :=
  (∀ x y, T (x + y) = T x + T y) ∧
  (∀ (a : K) (x : K × K), T (a*x.1, a*x.2) = (a*(T x).1, a*(T x).2)) ∧
  (∀ x, T (shift x) = shift (T x))

def spectrumPair (v : K × K) := (v.1 + v.2, v.1 - v.2)

theorem main : ∀ (K : Type) [Field K], (2 : K) ≠ 0 →
  (∀ T : K × K → K × K, equivariant T ↔ ∃ a b : K, T = act a b) ∧
  Function.Bijective (spectrumPair (K := K)) ∧
  (∀ a b : K, act a b (1,1) = (a+b,a+b) ∧ act a b (1,-1) = (a-b,-(a-b))) ∧
  (act (1 : K) (-1) (1,1) = (0,0) ∧ act (1 : K) (-1) (1,-1) = (2,-2)) ∧
  (∃ S T : K × K → K × K, equivariant S ∧ equivariant T ∧
    S ≠ 0 ∧ T ≠ 0 ∧ S ∘ T = 0) ∧
  ¬ ∃ φ : (K × K → K × K) → K,
    (∀ S T, equivariant S → equivariant T → φ S = φ T → S = T) ∧
    (∀ S T, equivariant S → equivariant T → φ (S + T) = φ S + φ T) ∧
    (∀ S T, equivariant S → equivariant T → φ (S ∘ T) = φ S * φ T) := by sorry

end OMA.S_mo_356622_c2
