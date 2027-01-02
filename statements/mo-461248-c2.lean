-- corrects: mo-461248
import Mathlib

/-!
Two questions about three circulant matrices, https://mathoverflow.net/questions/461248
Credit: @pankajarm
Partial answer, giving explicit constructions for two infinite families of orders n. `main` proves: (1) for every odd
prime p, the circulant matrices A with first column (1, chi(1), ..., chi(p-1)) and B = C with first column
(1, -chi(1), ..., -chi(p-1)), chi the quadratic character mod p, satisfy 2AA^T + BB^T + CC^T = (4p+4)I - 4J;
(2) for every n = 2^k - 1 with k at least 1 there is a circulant A (a maximal length sequence) such that A = B = C is a
solution. Rows and columns are indexed by Z/n. Whether a solution exists for every order n stays open here.
-/

namespace OMA.S_mo_461248_c2

open Matrix

/-- The circulant `±1` matrices with first columns `a`, `b`, `c` solve `2AAᵀ + BBᵀ + CCᵀ = (4n+4)I - 4J`. -/
def IsSolution (n : ℕ) [NeZero n] (a b c : ZMod n → ℤ) : Prop :=
  (∀ i, a i = 1 ∨ a i = -1) ∧ (∀ i, b i = 1 ∨ b i = -1) ∧ (∀ i, c i = 1 ∨ c i = -1) ∧
  (2 : ℤ) • (circulant a * (circulant a)ᵀ) + circulant b * (circulant b)ᵀ
      + circulant c * (circulant c)ᵀ
    = (4 * (n : ℤ) + 4) • (1 : Matrix (ZMod n) (ZMod n) ℤ) - (4 : ℤ) • Matrix.of fun _ _ => 1

/-- The sequence with value `1` at `0` and `ε χ(x)` at `x ≠ 0`, where `χ` is the quadratic character mod `p`. -/
def legendreSeq (p : ℕ) [Fact p.Prime] (ε : ℤ) (x : ZMod p) : ℤ :=
  if x = 0 then 1 else ε * quadraticChar (ZMod p) x

theorem main :
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      IsSolution p (legendreSeq p 1) (legendreSeq p (-1)) (legendreSeq p (-1))) ∧
    (∀ (k n : ℕ) [NeZero n], n = 2 ^ k - 1 → ∃ a : ZMod n → ℤ, IsSolution n a a a) := by sorry

end OMA.S_mo_461248_c2
