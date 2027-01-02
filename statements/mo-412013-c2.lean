-- corrects: mo-412013
import Mathlib

/-!
A problem with the sextic Casimir of G₂, https://mathoverflow.net/questions/412013
Credit: @pankajarm
The asker counts 40 - 5 = 35 invariants in the sixth tensor power of the 7-dimensional representation R, and then a
36th, a symmetric sextic Casimir S taken to be primitive. `main` shows that on R nothing primitive of this kind exists:
for a multilinear form S of degree k on R = ℝ⁷ invariant under 𝔤₂, the polynomial S(x, ..., x) is c (x·x)^m if
k = 2m, in particular c (x·x)³ for k = 6, and it is 0 if k is odd. So S adds nothing to the 1₊ block of the metric.
𝔤₂ is defined concretely, as the derivations of the 7-dimensional cross product of the octonions.
The reviewed parent replaced G₂ by any group transitive on the sphere; here transitivity is not assumed but replaced
by computed derivations. This is a partial answer: the count of 35 and the tangle diagrams are not covered, and that a
symmetric S is determined by S(x, ..., x) is the usual polarization, not stated in `main`.
-/

namespace OMA.S_mo_412013_c2

/-- The representation `R`, the imaginary octonions. -/
abbrev R : Type := Fin 7 → ℝ

/-- The octonion cross product, with `e_i × e_{i+1} = e_{i+3}` (indices mod 7) and its cyclic shifts. -/
def cross (x y : R) : R := fun k =>
  (x (k + 4) * y (k + 5) - x (k + 5) * y (k + 4)) + (x (k + 1) * y (k + 3) - x (k + 3) * y (k + 1)) +
    (x (k + 2) * y (k + 6) - x (k + 6) * y (k + 2))

/-- `D ∈ 𝔤₂`: `D` is a derivation of the cross product. -/
def IsG2 (D : R →ₗ[ℝ] R) : Prop := ∀ x y, D (cross x y) = cross (D x) y + cross x (D y)

/-- Invariance of a `k`-linear form under `𝔤₂`. -/
def Invariant {k : ℕ} (S : ContinuousMultilinearMap ℝ (fun _ : Fin k => R) ℝ) : Prop :=
  ∀ D, IsG2 D → ∀ v : Fin k → R, ∑ i, S (Function.update v i (D (v i))) = 0

theorem main :
    (∀ S : ContinuousMultilinearMap ℝ (fun _ : Fin 6 => R) ℝ, Invariant S →
      ∃ c : ℝ, ∀ x : R, S (fun _ => x) = c * (∑ i, x i ^ 2) ^ 3) ∧
    (∀ (m : ℕ) (S : ContinuousMultilinearMap ℝ (fun _ : Fin (2 * m) => R) ℝ), Invariant S →
      ∃ c : ℝ, ∀ x : R, S (fun _ => x) = c * (∑ i, x i ^ 2) ^ m) ∧
    (∀ (m : ℕ) (S : ContinuousMultilinearMap ℝ (fun _ : Fin (2 * m + 1) => R) ℝ), Invariant S →
      ∀ x : R, S (fun _ => x) = 0) := by
  sorry

end OMA.S_mo_412013_c2
