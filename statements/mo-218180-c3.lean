-- corrects: mo-218180-c2
import Mathlib

/-!
# Optimizing a convex function and matrix spectral norms on the hypercube

MathOverflow 218180, https://mathoverflow.net/questions/218180

The previous edition `mo-218180-c2` established an exponential lower bound
`2 ^ n - 1` for deterministic adaptive value-oracle algorithms on general
convex functions on `[-1, 1]^n`, leaving open both stronger first-order
(subgradient / gradient) oracle models and the explicit matrix spectral-norm
family asked about in the source question:
`g(x) = SpectralNorm(A + x_1 M_1 + ... + x_n M_n)` where `A` and `M_i` are
real symmetric `2n × 2n` matrices with entries in `{-1, 0, 1}` and
`M_1, ..., M_n` are simultaneously diagonalizable.

This edition extends the framework of `mo-218180-c2` to address both parts:
1. For general convex functions on `[-1, 1]^n`, even a deterministic adaptive
   first-order oracle algorithm receiving both the value `g(x)` and the exact
   gradient (which is also a global subgradient) on globally convex, everywhere
   differentiable functions satisfying the attainability promise
   `∃ v, g(vertex v) < c` must still make at least `2 ^ n - 1` queries in the
   worst case to find a vertex that either minimizes `g` on `{-1, 1}^n` or
   satisfies `g(vertex v) < c`.
2. Every spectral-norm objective `x ↦ SpectralNorm(A + ∑ i, x_i M_i)` is
   convex on `ℝ^n`.
3. For the explicit matrix spectral-norm problem, an explicit computable
   linear-size reduction (`n = numVars + 4 * numClauses`) maps every 3-CNF
   formula `Φ` to a valid `2n × 2n` real symmetric ternary instance
   `(redA Φ, redM Φ)` whose matrices `redM Φ i` are simultaneously orthogonally
   diagonalizable (in fact diagonal), with an assignment-faithful `[2, 3]` gap:
   every satisfying assignment extends to a vertex of norm `≤ 2`, every vertex
   of norm `< 3` projects to a satisfying assignment, and for any threshold
   `c ∈ (2, 3]`, any vertex that either minimizes the spectral norm on
   `{-1, 1}^n` or beats `< c` decides satisfiability of `Φ` and recovers a
   satisfying assignment whenever `Φ` is satisfiable.
-/

namespace OMA.S_mo_218180_c3

abbrev Vertex (n : ℕ) := Fin n → Bool

def vertex {n : ℕ} (v : Vertex n) : Fin n → ℝ :=
  fun i => if v i then 1 else -1

def cube (n : ℕ) : Set (Fin n → ℝ) :=
  Set.Icc (fun _ => -1) (fun _ => 1)

/-- `s` is a subgradient of `g` at `x` on the set `S`. -/
def IsSubgradientOn {n : ℕ} (S : Set (Fin n → ℝ)) (g : (Fin n → ℝ) → ℝ)
    (x s : Fin n → ℝ) : Prop :=
  ∀ y ∈ S, g x + ∑ i : Fin n, s i * (y i - x i) ≤ g y

/-- `g` is Fréchet differentiable at `x` with gradient `s`. -/
def HasGradAt {n : ℕ} (g : (Fin n → ℝ) → ℝ) (s x : Fin n → ℝ) : Prop :=
  HasFDerivAt g (∑ i : Fin n, s i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) x

/-- Deterministic adaptive first-order (value and gradient/subgradient) oracle
algorithm querying points in `[-1, 1]^n`. -/
inductive FirstOrderTree (n : ℕ) where
  | answer (v : Vertex n)
  | query (x : ↥(cube n)) (next : ℝ → (Fin n → ℝ) → FirstOrderTree n)

/-- Output vertex and number of first-order oracle queries made on `(g, sg)`. -/
def FirstOrderTree.run {n : ℕ} (g : (Fin n → ℝ) → ℝ)
    (sg : (Fin n → ℝ) → (Fin n → ℝ)) : FirstOrderTree n → Vertex n × ℕ
  | .answer v => (v, 0)
  | .query x next =>
    let r := (next (g x.val) (sg x.val)).run g sg
    (r.1, r.2 + 1)

/-- Smooth globally convex oracle instance with exact gradient (and global
subgradient) `sg` and attainability promise `∃ v, g (vertex v) < c`. -/
def SmoothInstanceOK {n : ℕ} (c : ℝ) (g : (Fin n → ℝ) → ℝ)
    (sg : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ConvexOn ℝ Set.univ g ∧
  (∀ x, HasGradAt g (sg x) x) ∧
  (∀ x, IsSubgradientOn Set.univ g x (sg x)) ∧
  ∃ v : Vertex n, g (vertex v) < c

/-- Real spectral norm (Euclidean operator 2-norm) of a real square matrix. -/
noncomputable def spectralNorm {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  ‖(Matrix.toEuclideanLin B).toContinuousLinearMap‖

/-- Every entry of `B` lies in `{-1, 0, 1}`. -/
def HasTernaryEntries {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ i j, B i j = -1 ∨ B i j = 0 ∨ B i j = 1

/-- The matrices `M i` are simultaneously orthogonally diagonalizable over `ℝ`. -/
def SimultaneouslyDiagonalizable {m n : ℕ}
    (M : Fin n → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∃ U : Matrix (Fin m) (Fin m) ℝ,
    U.transpose * U = 1 ∧ U * U.transpose = 1 ∧
    ∀ i, ∃ d : Fin m → ℝ, U.transpose * M i * U = Matrix.diagonal d

/-- Matrix spectral-norm objective `x ↦ ‖A + ∑ i, x_i M_i‖₂`. -/
noncomputable def SpectralObj {n : ℕ} (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (M : Fin n → Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (x : Fin n → ℝ) : ℝ :=
  spectralNorm (A + ∑ i : Fin n, x i • M i)

/-- Admissible `2n × 2n` real symmetric ternary spectral-norm instance with
simultaneously diagonalizable `M_1, ..., M_n`. -/
def ValidSpectralInstance {n : ℕ} (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (M : Fin n → Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) : Prop :=
  A.IsSymm ∧ HasTernaryEntries A ∧
  (∀ i, (M i).IsSymm ∧ HasTernaryEntries (M i)) ∧
  SimultaneouslyDiagonalizable M

/-- A literal on `numVars` Boolean variables: `(var, polarity)` where `true` is
positive and `false` is negated. -/
abbrev Literal (numVars : ℕ) := Fin numVars × Bool

/-- A 3-CNF formula with `numVars` variables and `numClauses` clauses. -/
abbrev ThreeCNF (numVars numClauses : ℕ) := Fin numClauses → Fin 3 → Literal numVars

def evalLiteral {numVars : ℕ} (α : Fin numVars → Bool) (lit : Literal numVars) : Bool :=
  α lit.1 == lit.2

def Satisfies {numVars numClauses : ℕ} (Φ : ThreeCNF numVars numClauses)
    (α : Fin numVars → Bool) : Prop :=
  ∀ j : Fin numClauses, ∃ r : Fin 3, evalLiteral α (Φ j r) = true

def Satisfiable {numVars numClauses : ℕ} (Φ : ThreeCNF numVars numClauses) : Prop :=
  ∃ α : Fin numVars → Bool, Satisfies Φ α

/-- Dimension parameter `n = numVars + 4 * numClauses` of the 3-CNF reduction. -/
abbrev redDim (numVars numClauses : ℕ) : ℕ := numVars + 4 * numClauses

/-- Embed an original variable index into the reduced problem's coordinate indices. -/
def embedVar {numVars numClauses : ℕ} (i : Fin numVars) :
    Fin (redDim numVars numClauses) :=
  ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩

/-- Explicit diagonal entries of `A` in the linear-size 3-CNF reduction. -/
def redADiag {numVars numClauses : ℕ} (_Φ : ThreeCNF numVars numClauses)
    (k : Fin (2 * redDim numVars numClauses)) : ℤ :=
  if k.1 < numClauses then -1
  else if k.1 < 4 * numClauses then 1
  else if k.1 < 7 * numClauses then -1
  else 0

/-- Explicit diagonal entries of `M_i` in the linear-size 3-CNF reduction. -/
def redMDiag {numVars numClauses : ℕ} (Φ : ThreeCNF numVars numClauses)
    (i : Fin (redDim numVars numClauses))
    (k : Fin (2 * redDim numVars numClauses)) : ℤ :=
  if k.1 < numClauses then
    if i.1 = numVars + 3 * k.1 ∨ i.1 = numVars + 3 * k.1 + 1 ∨
        i.1 = numVars + 3 * k.1 + 2 then 1 else 0
  else if hk2 : k.1 < 4 * numClauses then
    let t := k.1 - numClauses
    let j : Fin numClauses := ⟨t / 3, by omega⟩
    let r : Fin 3 := ⟨t % 3, by omega⟩
    let lit := Φ j r
    if i.1 = numVars + t then 1
    else if i.1 = lit.1.1 then (if lit.2 then -1 else 1)
    else 0
  else if hk3 : k.1 < 7 * numClauses then
    let t := k.1 - 4 * numClauses
    let j : Fin numClauses := ⟨t / 3, by omega⟩
    let r : Fin 3 := ⟨t % 3, by omega⟩
    let lit := Φ j r
    if i.1 = numVars + t then 1
    else if i.1 = lit.1.1 then (if lit.2 then -1 else 1)
    else 0
  else 0

def redA {numVars numClauses : ℕ} (Φ : ThreeCNF numVars numClauses) :
    Matrix (Fin (2 * redDim numVars numClauses)) (Fin (2 * redDim numVars numClauses)) ℝ :=
  Matrix.diagonal (fun k => (redADiag Φ k : ℝ))

def redM {numVars numClauses : ℕ} (Φ : ThreeCNF numVars numClauses)
    (i : Fin (redDim numVars numClauses)) :
    Matrix (Fin (2 * redDim numVars numClauses)) (Fin (2 * redDim numVars numClauses)) ℝ :=
  Matrix.diagonal (fun k => (redMDiag Φ i k : ℝ))

theorem main :
    (∀ (n : ℕ) (c : ℝ) (t : FirstOrderTree n),
      (∀ g sg, SmoothInstanceOK c g sg →
        (∀ w : Vertex n, g (vertex (t.run g sg).1) ≤ g (vertex w)) ∨
          g (vertex (t.run g sg).1) < c) →
      ∃ g sg, SmoothInstanceOK c g sg ∧ 2 ^ n - 1 ≤ (t.run g sg).2) ∧
    (∀ (n : ℕ) (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
        (M : Fin n → Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ),
      ConvexOn ℝ Set.univ (SpectralObj A M)) ∧
    (∀ (numVars numClauses : ℕ) (Φ : ThreeCNF numVars numClauses),
      let A := redA Φ
      let M := redM Φ
      ValidSpectralInstance A M ∧
      (∀ α : Fin numVars → Bool, Satisfies Φ α →
        ∃ y : Vertex (redDim numVars numClauses),
          (∀ i : Fin numVars, y (embedVar i) = α i) ∧
          SpectralObj A M (vertex y) ≤ 2) ∧
      (∀ y : Vertex (redDim numVars numClauses),
        SpectralObj A M (vertex y) < 3 →
        Satisfies Φ (fun i : Fin numVars => y (embedVar i))) ∧
      (∀ (c : ℝ), 2 < c → c ≤ 3 →
        ∀ y : Vertex (redDim numVars numClauses),
          ((∀ w : Vertex (redDim numVars numClauses),
              SpectralObj A M (vertex y) ≤ SpectralObj A M (vertex w)) ∨
            SpectralObj A M (vertex y) < c) →
          (Satisfiable Φ ↔ SpectralObj A M (vertex y) < c) ∧
          (Satisfiable Φ → Satisfies Φ (fun i : Fin numVars => y (embedVar i))))) := by
  sorry

end OMA.S_mo_218180_c3
