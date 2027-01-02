-- corrects: mo-80383
import Mathlib

/-!
https://mathoverflow.net/questions/80383

An application of the minimal primes of maximal dimension to the dimension
filtration. For arbitrary modules, the intersection of the kernels of
localization at these primes (written using denominators) is the largest
submodule of lower-dimensional support. Its quotient is pure in dimension n
if nonzero. No finiteness of the set of components or generators is needed.
-/
namespace OMA.S_mo_80383_c2

variable {R : Type} [CommRing R]

def TopPrime (n : ℕ) (p : PrimeSpectrum R) : Prop :=
  Minimal (fun _ : PrimeSpectrum R => True) p ∧
  ∃ c : Fin (n+1) → PrimeSpectrum R, StrictMono c ∧ c 0 = p

def FullSupportDim (R : Type) [CommRing R] (n : ℕ) (M : Type)
    [AddCommGroup M] [Module R M] : Prop :=
  ∃ c : Fin (n+1) → PrimeSpectrum R, StrictMono c ∧ ∀ i, c i ∈ Module.support R M

theorem main : ∀ (R : Type) [CommRing R] (n : ℕ),
    (∃ c : Fin (n+1) → PrimeSpectrum R, StrictMono c) →
    (¬ ∃ c : Fin (n+2) → PrimeSpectrum R, StrictMono c) →
    ∀ (M : Type) [AddCommGroup M] [Module R M], ∃ D : Submodule R M,
      (∀ x : M, x ∈ D ↔ ∀ p : PrimeSpectrum R, TopPrime n p →
        ∃ s ∉ p.asIdeal, s • x = 0) ∧
      IsGreatest {N : Submodule R M | ¬ FullSupportDim R n N} D ∧
      ∀ L : Submodule R (M ⧸ D), L ≠ ⊥ → FullSupportDim R n L := by sorry

end OMA.S_mo_80383_c2
