-- corrects: arxiv-2301.00098
import Mathlib

/-!
The descendants of the 3d-index
Source: https://arxiv.org/abs/2301.00098 (Zhihao Duan, Stavros Garoufalidis, Jie Gu)
Credit: @pankajarm
Background result: an implication between the conjectured properties, not a proof of them for the 3d-index. Let F be a
field (think of the rational functions in q) inside a field K (think of q-series), and let I(n,n') in K, for integers
n, n', satisfy a pair of linear difference equations, of order r in n and of order s in n', with coefficients in F
(depending on n only in the first equation, on n' only in the second) whose first and last coefficients never vanish. Then I is determined by the finite r × s matrix I(i,j), 0 ≤ i < r,
0 ≤ j < s, and factors bilinearly: I(n,n') = ∑ P_i(n) I(i,j) Q_j(n'), where P_i and Q_j take values in F, solve the two
equations, and depend only on the equations. Conversely every such bilinear form solves both equations. So property 2
(the pair of equations, with non-vanishing end coefficients) gives property 3 and the algebraic shape of property 1.
That the 3d-index satisfies such equations, holomorphic blocks, and the asymptotics (property 4) stay open here.
-/

namespace OMA.S_arxiv_2301_00098_c2

/-- `y` solves the linear difference equation `∑_{j ≤ r} a_j(n) y(n + j) = 0` for all integers `n` -/
def Solves {F K : Type} [Field F] [Field K] [Algebra F K] (r : ℕ) (a : ℕ → ℤ → F) (y : ℤ → K) : Prop :=
  ∀ n : ℤ, ∑ j ∈ Finset.range (r + 1), algebraMap F K (a j n) * y (n + j) = 0

/-- the equation has order exactly `r` at every `n` -/
def Regular {F : Type} [Field F] (r : ℕ) (a : ℕ → ℤ → F) : Prop :=
  ∀ n : ℤ, a 0 n ≠ 0 ∧ a r n ≠ 0

theorem main : ∀ (F K : Type) [Field F] [Field K] [Algebra F K] (r s : ℕ) (a b : ℕ → ℤ → F),
    Regular r a → Regular s b →
    ∃ (P Q : ℕ → ℤ → F),
      (∀ i < r, Solves (K := F) r a (P i) ∧ ∀ j < r, P i j = if i = j then 1 else 0) ∧
      (∀ i < s, Solves (K := F) s b (Q i) ∧ ∀ j < s, Q i j = if i = j then 1 else 0) ∧
      ∀ I : ℤ → ℤ → K,
        ((∀ n', Solves r a (fun n => I n n')) ∧ (∀ n, Solves s b (fun n' => I n n'))) ↔
        ∀ n n', I n n' = ∑ i ∈ Finset.range r, ∑ j ∈ Finset.range s,
          algebraMap F K (P i n) * I i j * algebraMap F K (Q j n') := by sorry

end OMA.S_arxiv_2301_00098_c2
