-- corrects: arxiv-2410.22259
import Mathlib

/-!
# The Néron–Severi lattice of F(X) for a very general cubic fourfold in 𝒞₂₀

Source: https://arxiv.org/abs/2410.22259
Credit: @pankajarm; the paper is by Corey Brooke, Sarah Frei and Lisa Marquand.

In the basis g, λ the BBF form on NS(F) is q(a g + b λ) = 6a² + 4ab − 6b², and O(NS(F)) is generated
by ±1 and the matrices A = (3 −2; 4 −3), B = (3 4; −2 −3). This proves the lattice facts used in
Lemmas 4.3–4.5: A and B are isometries of q with A² = B² = 1; AB = (13 18; 18 25) has infinite
order; q represents no class of square −2 (so the movable and positive cones agree); and B g =
3g − 2λ has square 6. This is background: the geometric statements (Bir(F) ≅ ℤ, two cubics with
isomorphic Fano varieties) and the open question whether birational Fano varieties of lines force
birational cubic fourfolds are not covered.
-/

namespace OMA.S_arxiv_2410_22259_c2

/-- The BBF form on NS(F) in the basis g, λ. -/
def q (v : Fin 2 → ℤ) : ℤ := 6 * v 0 ^ 2 + 4 * v 0 * v 1 - 6 * v 1 ^ 2

/-- The isometry A, acting on coordinate columns. -/
def A : Matrix (Fin 2) (Fin 2) ℤ := !![3, -2; 4, -3]

/-- The isometry B, acting on coordinate columns. -/
def B : Matrix (Fin 2) (Fin 2) ℤ := !![3, 4; -2, -3]

theorem main :
    (∀ v : Fin 2 → ℤ, q (A.mulVec v) = q v) ∧
    (∀ v : Fin 2 → ℤ, q (B.mulVec v) = q v) ∧
    A * A = 1 ∧ B * B = 1 ∧
    A * B = !![13, 18; 18, 25] ∧
    (∀ n : ℕ, 0 < n → (A * B) ^ n ≠ 1) ∧
    (∀ v : Fin 2 → ℤ, q v ≠ -2) ∧
    B.mulVec ![1, 0] = ![3, -2] ∧ q ![3, -2] = 6 := by sorry

end OMA.S_arxiv_2410_22259_c2
