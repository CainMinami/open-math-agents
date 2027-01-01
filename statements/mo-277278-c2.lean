-- corrects: mo-277278
import Mathlib

/-!
MathOverflow 277278. Precompute forbidden cardinalities from the fixed box
relaxation alone. A fractional vertex rules out a closed upper ray for a cap,
or its own level for an equality. Each face on which the sum is injective
(a vertex or a nonhorizontal edge) rules out the open interval between its
minimum and maximum sums. Only the fixed faces are needed, even for non-TU data.
-/

namespace OMA.S_mo_277278_c2
noncomputable section

abbrev X (n : ℕ) := Fin n → ℝ
abbrev Row (m n : ℕ) := Fin m ⊕ (Fin n ⊕ Fin n)

variable {m n : ℕ}

def weight : X n →ₗ[ℝ] ℝ := ∑ j : Fin n, LinearMap.proj j

def binary (x : X n) : Prop := ∀ j, x j = 0 ∨ x j = 1

def row (A : Matrix (Fin m) (Fin n) ℝ) : Row m n → (X n →ₗ[ℝ] ℝ)
  | .inl i => (LinearMap.proj i).comp A.mulVecLin
  | .inr (.inl j) => LinearMap.proj j
  | .inr (.inr j) => -LinearMap.proj j

def rhs (b : Fin m → ℝ) : Row m n → ℝ
  | .inl i => b i
  | .inr (.inl _) => 1
  | .inr (.inr _) => 0

variable (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)

def base : Set (X n) := {x | ∀ i, row A i x ≤ rhs b i}

def face (s : Finset (Row m n)) : Set (X n) :=
  {x | x ∈ base A b ∧ ∀ i ∈ s, row A i x = rhs b i}

def levels (exactSum : Bool) (r : ℝ) : Set ℝ :=
  if exactSum then {r} else Set.Ici r

def poly (exactSum : Bool) (t : ℝ) : Set (X n) :=
  {x | x ∈ base A b ∧ t ∈ levels exactSum (weight x)}

def forbidden (exactSum : Bool) : Set ℝ :=
  {t | ∃ s : Finset (Row m n),
    (∃ x, face A b s = {x} ∧ ¬ binary x ∧ t ∈ levels exactSum (weight x)) ∨
    ((face A b s).Nonempty ∧ Set.InjOn weight (face A b s) ∧
      t ∈ Set.Ioo (sInf (weight '' face A b s)) (sSup (weight '' face A b s)))}

theorem main : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (exactSum : Bool),
    {t | ∀ x ∈ (poly A b exactSum t).extremePoints ℝ, binary x} =
      (forbidden A b exactSum)ᶜ := by sorry

end
end OMA.S_mo_277278_c2
