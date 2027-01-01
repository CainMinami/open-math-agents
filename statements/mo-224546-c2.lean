-- corrects: mo-224546
import Mathlib

namespace OMA.S_mo_224546_c2

open Matrix

/-! An eigenbasis exists exactly when real eigenvectors span the space.
For each t, eliminate the second block away from the diagonal level set
d = t. At a pole the remaining variables are indexed only by that level
set. Away from poles the reduced system is the symmetric Schur pencil
D₁ - tI + B (D₂ - tI)⁻¹ Bᵀ.
Source https://mathoverflow.net/questions/224546 -/

def Diagonalizable {ι : Type} [Fintype ι] (A : Matrix ι ι ℝ) : Prop :=
  Submodule.span ℝ {v : ι → ℝ | ∃ t : ℝ, A.mulVec v = t • v} = ⊤

variable {m n : ℕ}

noncomputable def liftSecond (d : Fin n → ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (t : ℝ) (x : Fin m → ℝ) (z : {j // d j = t} → ℝ) (j : Fin n) : ℝ :=
  if h : d j = t then z ⟨j, h⟩ else (∑ i, B i j * x i) / (d j - t)

def reduced (a : Fin m → ℝ) (d : Fin n → ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (t : ℝ) (x : Fin m → ℝ) (z : {j // d j = t} → ℝ) : Prop :=
  (∀ j, d j = t → (∑ i, B i j * x i) = 0) ∧
  ∀ i, (a i - t) * x i + (∑ j, B i j * liftSecond d B t x z j) = 0

theorem main :
    ∀ (m n : ℕ) (a : Fin m → ℝ) (d : Fin n → ℝ) (B : Matrix (Fin m) (Fin n) ℝ),
      Diagonalizable (fromBlocks (diagonal a) B (-B.transpose) (diagonal d)) ↔
      Submodule.span ℝ {v : Fin m ⊕ Fin n → ℝ |
        ∃ (t : ℝ) (x : Fin m → ℝ) (z : {j // d j = t} → ℝ),
          reduced a d B t x z ∧ v = Sum.elim x (liftSecond d B t x z)} = ⊤ := by
  sorry

end OMA.S_mo_224546_c2
