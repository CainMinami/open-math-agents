import Mathlib

/-!
# On the set of indices of irreducible depth 3 subfactors
Source: https://mathoverflow.net/questions/308367
Credit: @SirMacke

The index set concerns irreducible finite-index inclusions of type II₁
factors. No hyperfiniteness assumption is made. We use the Jones tower
A 0 = N, A 1 = M, A (k+1) = M_k, with e k the projection in M_(k+1)
for A k ⊆ A (k+1). All levels can be represented on the trace Hilbert
space of the last level, with the same faithful normal tracial vector.

We use exact depth, the first basic construction in the tower of relative
commutants (Bakshi and Guin, New York J. Math. 31 (2025), §3,
https://nyjm.albany.edu/j/2025/31-32v.pdf). In particular, depth three
uses N' ∩ M₁, N' ∩ M₂, N' ∩ M₃. All three questions below are parameterized
by depth, including for the final inquiry about n > 3. The explicit guess
in the post concerns I₃.
-/

namespace OMA.S_mo_308367

open Set Filter
open scoped InnerProductSpace

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/40cbb159d0bbac685afa86130567b8e8a248b37c/statements/mo-265306.lean (via LTS Wiki)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def IsIrreducible (N M : VonNeumannAlgebra H) : Prop :=
  ∀ x ∈ M, (∀ a ∈ N, a * x = x * a) → ∃ z : ℂ, x = z • (1 : H →L[ℂ] H)

noncomputable def traceValue (ξ : H) (x : H →L[ℂ] H) : ℂ :=
  ⟪ξ, x ξ⟫_ℂ

def IsII₁ (ξ : H) (M : VonNeumannAlgebra H) : Prop :=
  IsIrreducible M M ∧ ¬ FiniteDimensional ℂ M.toStarSubalgebra ∧
  ‖ξ‖ = 1 ∧ (∀ x ∈ M, x ξ = 0 → x = 0) ∧
  ∀ x ∈ M, ∀ y ∈ M, traceValue ξ (x * y) = traceValue ξ (y * x)

def sandwich (S : Set (H →L[ℂ] H)) (p : H →L[ℂ] H) : Set (H →L[ℂ] H) :=
  ↑(Submodule.span ℂ {z | ∃ x ∈ S, ∃ y ∈ S, z = x * p * y})

/-- Compression by p implements the trace-preserving conditional expectation
onto A, characterized by the trace pairing with A. The Markov trace identity
fixes the index λ, and C is the linear span B p B (finite index). -/
def BasicStep (ξ : H) (A B C : VonNeumannAlgebra H) (p : H →L[ℂ] H) (idx : ℝ) : Prop :=
  A ≤ B ∧ B ≤ C ∧ p ∈ C ∧ star p = p ∧ p * p = p ∧
  (∀ a ∈ A, p * a = a * p) ∧
  (∀ x ∈ B, ∃ y ∈ A, p * x * p = y * p ∧
    ∀ a ∈ A, traceValue ξ (a * x) = traceValue ξ (a * y)) ∧
  (∀ x ∈ B, (idx : ℂ) * traceValue ξ (x * p) = traceValue ξ x) ∧
  (C : Set (H →L[ℂ] H)) = sandwich B p

def relative (N M : VonNeumannAlgebra H) : Set (H →L[ℂ] H) :=
  {x | x ∈ M ∧ ∀ a ∈ N, a * x = x * a}

/-- Stage k tests the Jones projection e_(k+1) in the usual one-based
numbering. The index of the first successful stage is depth minus one. -/
def Stabilizes (A : ℕ → VonNeumannAlgebra H) (e : ℕ → H →L[ℂ] H) (k : ℕ) : Prop :=
  relative (A 0) (A (k + 2)) = sandwich (relative (A 0) (A (k + 1))) (e k)

def exactIndices (n : ℕ) : Set ℝ :=
  {idx | 0 < idx ∧ 0 < n ∧
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (A : ℕ → VonNeumannAlgebra H) (e : ℕ → H →L[ℂ] H) (ξ : H),
      (∀ k ≤ n + 1, IsII₁ ξ (A k)) ∧ IsIrreducible (A 0) (A 1) ∧
      (∀ k < n, BasicStep ξ (A k) (A (k + 1)) (A (k + 2)) (e k) idx) ∧
      Stabilizes A e (n - 1) ∧ ∀ k < n - 1, ¬ Stabilizes A e k}

/-- Include the trivial inclusion at depth two as in the source's convention
I₂ = ℤ_{>0}. At every depth under discussion (n ≥ 3) depth is exact. -/
def indices (n : ℕ) : Set ℝ :=
  if n = 2 then insert 1 (exactIndices n) else exactIndices n

def Q1 (n : ℕ) : Prop := ∀ x : ℝ, ¬ AccPt x (𝓟 (indices n))

def Q2 (n : ℕ) : Prop :=
  ∀ᶠ x : ℝ in atTop, (indices n ∩ Icc (x - 1) x).Finite ∧
    ((indices n ∩ Icc (x - 1) x).ncard : ℝ) ≤ x

def gaps (n : ℕ) : Set ℝ :=
  {d | ∃ a ∈ indices n, ∃ b ∈ indices n, a ≠ b ∧ d = |a - b|}

noncomputable def epsilon (n : ℕ) : ℝ := sInf (gaps n)

def Q3 (n : ℕ) : Prop := 0 < epsilon n

/-- Palcoux's guess for the three successive questions. -/
theorem main : Q1 3 ∧ Q2 3 ∧ ¬ Q3 3 := by
  sorry

end OMA.S_mo_308367
