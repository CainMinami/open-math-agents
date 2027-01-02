-- corrects: mo-495205
import Mathlib

/-!
Explicit generators for filtrations in Klyachko's classification of toric vector bundles,
https://mathoverflow.net/questions/495205
Credit: @pankajarm
Partial answer, for the basic example, the tangent bundle. Its Klyachko data (taken here as the definition `tan`) is
`E = N ⊗ K = Kⁿ` and, for a ray with primitive generator `v`, `E^v(i) = E` for `i ≤ 0`, `E^v(1) = K v`, `E^v(i) = 0` for
`i ≥ 2`. `main` proves: (1) on a smooth maximal cone, with ray generators a `ℤ`-basis `v` of `N = ℤⁿ` and dual basis
`v.coord`, the vectors `v k` with `⟨v.coord k, v j⟩ ≥ i` form a basis of `E^{v j}(i)`, for every ray `v j` and every level
`i`, so one explicit basis of `E` serves the whole cone; (2) this cannot be done globally: for `n ≥ 2` no single basis of
`E` contains generators of `E^ρ(1)` for all `n + 1` rays `ρ` of the fan of `ℙⁿ`. Added to the parent: a concrete bundle
with its generators, and the global obstruction. Other bundles and general algorithms are not treated.
-/

namespace OMA.S_mo_495205_c2

/-- A lattice vector of `N = ℤⁿ` seen in `E = Kⁿ`. -/
def toE (K : Type) [Field K] {n : ℕ} (v : Fin n → ℤ) : Fin n → K := fun i => (v i : K)

/-- Klyachko's filtration of the tangent bundle for the ray with primitive generator `v`. -/
def tan (K : Type) [Field K] {n : ℕ} (v : Fin n → ℤ) (i : ℤ) : Submodule K (Fin n → K) :=
  if i ≤ 0 then ⊤ else if i = 1 then Submodule.span K {toE K v} else ⊥

/-- The ray generators of the fan of `ℙⁿ`: `-(e₁ + ... + eₙ)` and `e₁, ..., eₙ`. -/
def ray (n : ℕ) : Option (Fin n) → (Fin n → ℤ)
  | none => fun _ => -1
  | some j => Pi.single j 1

theorem main : ∀ (K : Type) [Field K] (n : ℕ),
    (∀ (v : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (j : Fin n) (i : ℤ),
      LinearIndependent K (fun k : {k : Fin n // i ≤ v.coord k (v j)} => toE K (v k.1)) ∧
      Submodule.span K (Set.range fun k : {k : Fin n // i ≤ v.coord k (v j)} => toE K (v k.1)) =
        tan K (v j) i) ∧
    (2 ≤ n → ¬ ∃ b : Module.Basis (Fin n) K (Fin n → K), ∀ ρ : Option (Fin n),
      ∃ S : Set (Fin n), tan K (ray n ρ) 1 = Submodule.span K (b '' S)) := by sorry

end OMA.S_mo_495205_c2
