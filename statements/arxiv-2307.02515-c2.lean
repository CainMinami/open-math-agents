-- corrects: arxiv-2307.02515
import Mathlib

/-!
Korovkin-type approximation results through summability methods in the Applied Science, https://arxiv.org/abs/2307.02515
M. del Carmen Listan-Garcia, Maria Pilar Romero de la Rosa

Questions (Section 4): "Does is it possible a unification of Korovkin-type approximation results in the several
variables setting?" and "Let A be a matrix defining a non-necessarily regular summability method ... for which matrices
A does is it possible to obtain a Korovkin-type result?"

Partial answer, for row-finite matrices A.
(1) For every compact K in R^d, every matrix A with nonnegative entries (no regularity is assumed), every filter l on the
index set (ordinary, statistical, ideal convergence, ...) and every sequence of positive linear operators T_k on C(K):
if the A-means of T_k g converge uniformly to g along l for the d + 2 test functions 1, x_1, ..., x_d and
x_1^2 + ... + x_d^2, then the A-means of T_k f converge uniformly to f along l for every f in C(K).
(2) Nonnegativity cannot be dropped, even for regular matrices: on K = [0, 1] there are a regular row-finite matrix A and
positive operators T_k whose A-means fix 1, x and x^2 exactly, while the A-means of T_k f do not tend to f for some f.

What stays open: which matrices with some negative entries work, rows with infinitely many entries, double sequences.

Model: row n of A is the finitely supported function `a n`, and the A-mean is the finite sum over k of a n k * T_k f.
Regular means: A-means of a convergent real sequence tend to its limit. The parent stated only the last convergence step
of a Korovkin proof. The argument for (1) is the classical one of Korovkin and Volkov applied to the A-means;
we did not check whether (2) is in the literature.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2307_02515_c2

/-- The `n`-th `A`-mean of the sequence `s`. -/
noncomputable def mean {V : Type} [AddCommMonoid V] [Module ℝ V] (a : ℕ → ℕ →₀ ℝ) (s : ℕ → V) (n : ℕ) : V :=
  ∑ k ∈ (a n).support, a n k • s k

/-- Coordinate functions and the sum of their squares on `K`. -/
def coord {d : ℕ} (K : Set (Fin d → ℝ)) (j : Fin d) : C(K, ℝ) := ⟨fun x => x.1 j, (continuous_apply j).comp continuous_subtype_val⟩

def sumSq {d : ℕ} (K : Set (Fin d → ℝ)) : C(K, ℝ) := 
  ⟨fun x => ∑ j, x.1 j ^ 2, continuous_finsetSum _ fun j _ => ((continuous_apply j).comp continuous_subtype_val).pow 2⟩

/-- A positive operator. -/
def Pos {d : ℕ} {K : Set (Fin d → ℝ)} (T : C(K, ℝ) →ₗ[ℝ] C(K, ℝ)) : Prop := ∀ f, 0 ≤ f → 0 ≤ T f

/-- A regular summability matrix. -/
def Regular (a : ℕ → ℕ →₀ ℝ) : Prop :=
  ∀ (s : ℕ → ℝ) (L : ℝ), Filter.Tendsto s Filter.atTop (nhds L) → Filter.Tendsto (mean a s) Filter.atTop (nhds L)

theorem main :
    (∀ (d : ℕ) (K : Set (Fin d → ℝ)) [CompactSpace K] (a : ℕ → ℕ →₀ ℝ) (l : Filter ℕ)
      (T : ℕ → C(K, ℝ) →ₗ[ℝ] C(K, ℝ)), (∀ n k, 0 ≤ a n k) → (∀ k, Pos (T k)) →
      Filter.Tendsto (mean a fun k => T k 1) l (nhds 1) →
      (∀ j, Filter.Tendsto (mean a fun k => T k (coord K j)) l (nhds (coord K j))) →
      Filter.Tendsto (mean a fun k => T k (sumSq K)) l (nhds (sumSq K)) →
      ∀ f, Filter.Tendsto (mean a fun k => T k f) l (nhds f)) ∧
    ∃ (a : ℕ → ℕ →₀ ℝ) (T : ℕ → C(Set.Icc (0 : Fin 1 → ℝ) 1, ℝ) →ₗ[ℝ] C(Set.Icc (0 : Fin 1 → ℝ) 1, ℝ)),
      Regular a ∧ (∀ k, Pos (T k)) ∧
      (∀ n, mean a (fun k => T k 1) n = 1 ∧ mean a (fun k => T k (coord _ 0)) n = coord _ 0 ∧
        mean a (fun k => T k (sumSq _)) n = sumSq _) ∧
      ∃ f, ¬ Filter.Tendsto (mean a fun k => T k f) Filter.atTop (nhds f) := by sorry

end OMA.S_arxiv_2307_02515_c2
