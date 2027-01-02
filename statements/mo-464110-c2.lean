-- corrects: mo-464110
import Mathlib

/-!
Is there a closed-form solution for max_D Tr(ADBD), https://mathoverflow.net/questions/464110
Credit: @pankajarm
D runs over the 0/1 diagonal matrices with m ones, written `sel J` with J a set of m indices.
`main` proves (1) Tr(A D B D) is the sum of A_ij B_ji over i, j in J (Iosif Pinelis's answer), and
(2) for every graph G on N vertices the matrices A = (adjacency matrix of G) + N * I and B = all ones
are positive semidefinite, and the maximum M for this pair satisfies M <= m N + m (m - 1), with
equality exactly when G has a clique with m vertices.
So the value of the maximum alone, without the maximizer, already decides the clique problem, even
for positive semidefinite A and B; this is the reduction indicated in Joseph Van Name's answer, here
with the semidefinite condition of the question. This is a partial answer: it is an obstruction to
an easily computed closed form, and no complexity class is formalized.
-/

namespace OMA.S_mo_464110_c2

open Matrix

/-- The 0/1 diagonal matrix with ones exactly at the indices in `J`. -/
def sel {N : ℕ} (J : Finset (Fin N)) : Matrix (Fin N) (Fin N) ℝ :=
  diagonal fun i => if i ∈ J then 1 else 0

/-- The values of `Tr(A D B D)` over the 0/1 diagonal matrices `D` with exactly `m` ones. -/
def values {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) (m : ℕ) : Set ℝ :=
  {t | ∃ J : Finset (Fin N), J.card = m ∧ t = trace (A * sel J * B * sel J)}

/-- The adjacency matrix of `G` plus `N` times the identity. -/
noncomputable def shifted {N : ℕ} (G : SimpleGraph (Fin N)) : Matrix (Fin N) (Fin N) ℝ :=
  open Classical in of fun i j => (if G.Adj i j then 1 else 0) + if i = j then (N : ℝ) else 0

/-- The all-ones matrix. -/
def ones (N : ℕ) : Matrix (Fin N) (Fin N) ℝ := of fun _ _ => 1

theorem main :
    (∀ (N : ℕ) (A B : Matrix (Fin N) (Fin N) ℝ) (J : Finset (Fin N)),
      trace (A * sel J * B * sel J) = ∑ i ∈ J, ∑ j ∈ J, A i j * B j i) ∧
    (∀ (N : ℕ) (G : SimpleGraph (Fin N)),
      (shifted G).PosSemidef ∧ (ones N).PosSemidef ∧
      ∀ (m : ℕ) (M : ℝ), IsGreatest (values (shifted G) (ones N) m) M →
        M ≤ m * N + m * (m - 1) ∧
        (M = m * N + m * (m - 1) ↔ ∃ s : Finset (Fin N), G.IsNClique m s)) := by sorry

end OMA.S_mo_464110_c2
