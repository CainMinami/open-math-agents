-- corrects: mo-353129
import Mathlib

/-!
https://mathoverflow.net/questions/353129

For any entrywise function we construct a spanning family of each complex
eigenspace directly from the singular data. For the square we also identify
the constant eigenvectors, a weighted constraint on every eigenvector, and
the entire top eigenspace in the flat singular spectrum case.
-/

namespace OMA.S_mo_353129_c2
open Matrix
noncomputable section
variable {n : ℕ}

abbrev Vec (n : ℕ) := Fin n → ℂ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def entrywise (X : Mat n) (g : ℝ → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => ↑(g (X i j))

def energy (W : Mat n) (d : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ k, (W i k * d k) ^ 2

def unitVec (j : Fin n) : Vec n := Pi.single j 1

/- Impose one additional linear equation by eliminating a nonzero pivot
among the current generating columns. A redundant equation changes nothing. -/
open Classical in
def impose (P : Module.End ℂ (Vec n)) (r : Vec n →ₗ[ℂ] ℂ) : Module.End ℂ (Vec n) :=
  if h : ∃ j, r (P (unitVec j)) ≠ 0 then
    let v := P (unitVec h.choose)
    P - (r.comp P).smulRight ((r v)⁻¹ • v)
  else P

def project : List (Vec n →ₗ[ℂ] ℂ) → Module.End ℂ (Vec n)
  | [] => LinearMap.id
  | r :: rs => impose (project rs) r

def generators (U V : Mat n) (d : Fin n → ℝ) (g : ℝ → ℝ) (z : ℂ) (j : Fin n) : Vec n :=
  let A : Matrix (Fin n) (Fin n) ℂ :=
    fun i l => ↑(g (∑ k, U i k * d k * V l k))
  let R := A.mulVecLin - z • (LinearMap.id : Module.End ℂ (Vec n))
  project (List.ofFn fun i : Fin n => (LinearMap.proj i).comp R) (unitVec j)

theorem main : ∀ {n : ℕ} [NeZero n] (X U V : Mat n) (d : Fin n → ℝ),
    Uᵀ * U = 1 → Vᵀ * V = 1 → (∀ k, 0 ≤ d k) →
    X = U * diagonal d * Vᵀ →
    (∀ (g : ℝ → ℝ) (z : ℂ) (x : Vec n),
      (x ≠ 0 ∧ entrywise X g *ᵥ x = z • x) ↔
      x ≠ 0 ∧ ∃ a : Vec n, x = ∑ j, a j • generators U V d g z j) ∧
    (let Y := entrywise X (fun t => t ^ 2)
     (∀ z : ℂ, Y *ᵥ (1 : Vec n) = z • (1 : Vec n) ↔ ∀ i, (energy U d i : ℂ) = z) ∧
     (∀ (z : ℂ) (x : Vec n), Y *ᵥ x = z • x →
       ∑ j, ((energy V d j : ℂ) - z) * x j = 0) ∧
     (∀ c : ℝ, (∀ k, d k = c) → ∀ x : Fin n → ℝ,
       Y *ᵥ (fun i => (x i : ℂ)) = (↑(c ^ 2) : ℂ) • (fun i => (x i : ℂ)) ↔
       ∀ i j, X i j ≠ 0 → x i = x j)) := by sorry

end
end OMA.S_mo_353129_c2
