-- corrects: mo-163111
import Mathlib

open Matrix

namespace OMA.S_mo_163111_c2

/-!
https://mathoverflow.net/questions/163111
消去首个标量主元。每步只累计 (a+d) × d 的修正量，省去 a × a
块的逐步更新。大块只做秩一消元，无需回代。稀疏实现的成本取决于填充，
这里不假定特定带宽，也不保证所有消元顺序都保持稀疏。
-/
noncomputable section

variable {ι : Type} {n d : ℕ}

def trim (F : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (L : Matrix ι (Fin (n+1)) ℝ) : Matrix ι (Fin n) ℝ :=
  of fun i j => L i j.succ - L i 0 / F 0 0 * F 0 j.succ

def trailing (F : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (trim F F).submatrix Fin.succ id

def reduceRhs (F : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (Y : Matrix (Fin (n+1)) (Fin d) ℝ) : Matrix (Fin n) (Fin d) ℝ :=
  of fun i j => Y i.succ j - F i.succ 0 / F 0 0 * Y 0 j

def sweep : (k : ℕ) → Matrix (Fin k) (Fin k) ℝ → Matrix ι (Fin k) ℝ →
    Matrix (Fin k) (Fin d) ℝ → Matrix ι (Fin d) ℝ
  | 0, _, _, _ => 0
  | k+1, F, L, Y =>
    (of fun i j => L i 0 / F 0 0 * Y 0 j) +
      sweep k (trailing F) (trim F L) (reduceRhs F Y)

def recover {a f : ℕ} (B : Matrix (Fin a) (Fin d) ℝ) (C : Matrix (Fin a) (Fin f) ℝ)
    (D : Matrix (Fin d) (Fin d) ℝ) (E : Matrix (Fin d) (Fin f) ℝ)
    (F : Matrix (Fin f) (Fin f) ℝ) (S : Matrix (Fin a) (Fin a) ℝ) :=
  let U := sweep f F (fromRows C E) Eᵀ
  let P := B - U.submatrix Sum.inl id
  let Q := D - U.submatrix Sum.inr id
  fromBlocks (S + P * Q⁻¹ * Pᵀ) P Pᵀ Q

theorem main : ∀ (a d f : ℕ)
    (A : Matrix (Fin a) (Fin a) ℝ) (B : Matrix (Fin a) (Fin d) ℝ)
    (C : Matrix (Fin a) (Fin f) ℝ) (D : Matrix (Fin d) (Fin d) ℝ)
    (E : Matrix (Fin d) (Fin f) ℝ) (F : Matrix (Fin f) (Fin f) ℝ),
    (fromBlocks (fromBlocks A B Bᵀ D) (fromRows C E) (fromRows C E)ᵀ F).PosDef →
    let Af := A - C * F⁻¹ * Cᵀ
    let Bf := B - C * F⁻¹ * Eᵀ
    let Df := D - E * F⁻¹ * Eᵀ
    ∀ S : Matrix (Fin a) (Fin a) ℝ, S = Af - Bf * Df⁻¹ * Bfᵀ →
      recover B C D E F S = fromBlocks Af Bf Bfᵀ Df := by sorry

end
end OMA.S_mo_163111_c2
