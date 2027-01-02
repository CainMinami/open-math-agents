-- corrects: mo-459632
import Mathlib

/-!
# MathOverflow 459632 — Schur 系数的秩一判据

采用题设中 Λₙ 的分次 Schur 基，按 Jacobi–Trudi 公式指定各基向量。
按分拆大小分次，最高非零分次给出总次数。
右端只用输入系数和固定的 Schur 乘法表。矩阵只需在 box 内取值。
线性方程的两边都是有限支撑向量，子式方程在有理数上求解。
-/
namespace OMA.S_mo_459632_c2

open MvPolynomial
noncomputable section


abbrev Part (n : ℕ) := {p : Fin n → ℕ // Antitone p}
abbrev Sym (n : ℕ) := ↥(symmetricSubalgebra (Fin n) ℚ)
abbrev Coordinates (n : ℕ) := Module.Basis (Part n) ℚ (Sym n)

variable {n : ℕ}

def weight (p : Part n) := ∑ i, p.val i

def schur (p : Part n) : MvPolynomial (Fin n) ℚ :=
  Matrix.det (Matrix.of fun i j : Fin n =>
    if i.val ≤ p.val i + j.val then hsymm (Fin n) ℚ (p.val i + j.val - i.val)
    else 0)

open Classical in
def box (n D : ℕ) : Finset (Part n) :=
  (Finset.Iic (fun _ : Fin n => D)).subtype (fun p => Antitone p)

def table (B : Coordinates n) (i j : Part n) := B.repr (B i * B j)

def criterion (B : Coordinates n) (c : Part n →₀ ℚ) : Prop :=
  let S := box n (c.support.sup weight)
  ∃ M : Part n → Part n → ℚ,
    (∑ i ∈ S, ∑ j ∈ S, M i j • table B i j) = c ∧
    (∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, ∀ l ∈ S,
      M i j * M k l = M i l * M k j) ∧
    ∃ i ∈ S, ∃ j ∈ S, 0 < weight i ∧ 0 < weight j ∧ M i j ≠ 0

theorem main :
    ∀ (n : ℕ) (B : Coordinates n)
    (jacobiTrudi : ∀ p, (B p).val = schur p)
    (c : Part n →₀ ℚ),
    (∃ f g : Sym n, 0 < f.val.totalDegree ∧ 0 < g.val.totalDegree ∧
      f * g = B.repr.symm c) ↔ criterion B c := by
  sorry

end
end OMA.S_mo_459632_c2
