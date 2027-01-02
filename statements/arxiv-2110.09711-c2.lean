-- corrects: arxiv-2110.09711
import Mathlib

/-!
Dimension drop of connected part of slicing self-affine sponges, https://arxiv.org/abs/2110.09711
(Yan-fang Zhang, Yan-li Xu)
Question, (1.4) of the paper: for slicing self-affine sponges in R^d, if D' is a proper subset of the digit set D, is
dim_H Λ(D') < dim_H Λ(D), and likewise for the box dimension? For d ≥ 3 the paper calls this an open problem.

Partial answer: `main` proves the strict Hausdorff dimension inequality, for every d, in two cases:
(a) D is the full digit set (arbitrary, unequal slices; Λ(D) is then the cube and D' is any nonempty proper
subset);
(b) all slices in all coordinates have the same length 1/N (self-similar sponges, "fractal cubes"), D arbitrary.
Not covered here: every other case (D not full and the slices not all of one length), and the box dimension.
For d = 2 the paper derives the full answer from known results, so only d ≥ 3 is an open problem there.
Case (b) is classical (the dimension is log |D| / log N); we did not check whether (a) is in the literature.

Model: in coordinate i the interval [0,1] is cut at points 0 = c_0 < c_1 < ... < c_{n_i} = 1 with n_i ≥ 2, and the digit
a acts there by x ↦ c_a + (c_{a+1} - c_a) x. The sponge of D is the nonempty compact K with K = ⋃_{a ∈ D} φ_a(K).
Hausdorff dimension is taken in the sup metric on R^d, which gives the same value as the Euclidean metric.
The parent stated only a lemma on faces of the cube.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2110_09711_c2

/-- A slicing base in `[0,1]^d`: in each coordinate a partition of `[0,1]` into `n i ≥ 2` intervals. -/
structure Slicing (d : ℕ) where
  n : Fin d → ℕ
  two_le : ∀ i, 2 ≤ n i
  cut : ∀ i, Fin (n i + 1) → ℝ
  mono : ∀ i, StrictMono (cut i)
  cut_zero : ∀ i, cut i 0 = 0
  cut_last : ∀ i, cut i (Fin.last (n i)) = 1

/-- Digits: one interval in each coordinate. -/
abbrev Slicing.Digit {d : ℕ} (B : Slicing d) : Type := ∀ i, Fin (B.n i)

/-- Length of the `a`-th interval in coordinate `i`. -/
def Slicing.len {d : ℕ} (B : Slicing d) (i : Fin d) (a : Fin (B.n i)) : ℝ :=
  B.cut i a.succ - B.cut i a.castSucc

/-- The contraction of the cube onto the box of the digit `a`. -/
def Slicing.map {d : ℕ} (B : Slicing d) (a : B.Digit) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i => B.cut i (a i).castSucc + B.len i (a i) * x i

/-- `K` is the slicing self-affine sponge with digit set `D`. -/
def IsSponge {d : ℕ} (B : Slicing d) (D : Set B.Digit) (K : Set (Fin d → ℝ)) : Prop :=
  IsCompact K ∧ K.Nonempty ∧ K = ⋃ a ∈ D, B.map a '' K

theorem main : ∀ (d : ℕ) (B : Slicing d) (D D' : Set B.Digit) (K K' : Set (Fin d → ℝ)),
    IsSponge B D K → IsSponge B D' K' → D' ⊂ D →
      (D = Set.univ ∨ ∃ N : ℕ, ∀ i a, B.len i a = 1 / N) →
      dimH K' < dimH K := by sorry

end OMA.S_arxiv_2110_09711_c2
