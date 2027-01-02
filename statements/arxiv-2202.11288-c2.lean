-- corrects: arxiv-2202.11288
import Mathlib

/-!
# Galerkin Cross-splitting and two-grid convergence for nonlocal block-structured systems

Source: https://arxiv.org/abs/2202.11288 (Minghua Chen, Rongjun Cao, and Stefano Serra-Capizzano,
Fast algebraic multigrid for block-structured dense and Toeplitz-like-plus-Cross systems arising
from nonlocal diffusion problems, arXiv:2202.11288, source file AMG-22-1-22s.tex).

This corrected edition replaces the narrow parent formalization statements/arxiv-2202.11288.lean
(which stated only the leading Toeplitz block half of Lemma 3.1) with a complete formalization of
the paper's algebraic Galerkin coarsening lemma (Lemma 3.1, label lm3.1), Example 3.1 (label ex1),
and Section 4 two-grid convergence theory for the shifted-symmetric SPD block system (equations
eq: system1 and coeeq: system1), while correcting four genuine errors found in AMG-22-1-22s.tex:

1. Lemma 3.1 (lm3.1, lines 945-958): all five printed Cross-matrix coarsening formulas contain
   off-by-one index slips on the adjacent Toeplitz/Cross-border terms (a_{N_k-2i} instead of
   a_{N_k-2i+1} in p_i, a_{-N_k+2i} instead of a_{-N_k+2i-1} in q_i, p_{N_k-1}, b_{-N_k+2},
   q_{N_k-1}, c_{N_k-2} instead of p_{N_k}, b_{-N_k+1}, q_{N_k}, c_{N_k-1} in o, c_{N_k-2i}
   instead of c_{N_k-2i+1} in xi_i, and b_{-N_k+2i} instead of b_{-N_k+2i-1} in zeta_i). This
   file states all four coarse Toeplitz blocks and all five corrected Cross formulas, plus
   explicit N_k = 3 witnesses refuting each printed formula.
2. Remark after Lemma 4.7 (lem4.7, line 1118): claims the trigonometric symbol f_l(theta) has a
   unique zero at theta = 0; for every even l >= 2 it also vanishes at theta = pi (though f_l >= 0
   everywhere and f_l > 0 on (0, pi/2), so the Toeplitz combination remains positive definite).
3. Lemma 4.8 (lem 4.6 smooth, lines 1121-1128): claims smoothing constant eta = 1/2 for all
   0 < omega <= 1, which fails whenever omega * (2 - 2 * omega) < 1/2 (explicit witness at
   N = 2, r = 1, omega = 1/10, nu = e_0). This file states the exact bound eta = omega * (2 - 2 * omega)
   for 0 < omega <= 1, attaining eta = 1/2 at omega = 1/2.
4. Lemma 4.9 (adlm4.9, lines 1163 and 1204): prints approximation constant 1/24 instead of 24
   (explicit witness at N = 2, r = 1, nu = e_0 gives min_v ||nu - P v||_D^2 = 25/3 > 5/12 =
   (1/24) ||nu||_A^2), and its intermediate inequality -r a_1 / 8 >= a_0 / 48 fails at r = 1
   (1/8 < 10/48). This file states the corrected constant 24 for all N >= 2 and 1 <= r <= N - 1,
   which pairs with eta = 1/2 at omega = 1/2 to give Theorem 4.1 (the1): ||S_K T_K||_{A_K} <=
   sqrt(47/48) < 1.

What this theorem states:
(0) The parent statement verbatim: the 1-4-6-4-1 Galerkin formula for the leading Toeplitz block.
(1) Complete corrected Lemma 3.1 (lm3.1): all four coarse Toeplitz blocks (A, Bbar, Cbar, Dbar)
    and all five corrected Cross terms (p, q, o, xi, zeta) for every odd N_k = 2m + 1 >= 3.
(2) Explicit N_k = 3 witnesses refuting all five printed off-by-one formulas of Lemma 3.1.
(3) Example 3.1 (ex1): exact 7 x 7 Galerkin matrix for A = I_7, D = I_8, B = 1, C = 1.
(4) Abstract Ruge-Stueben smoothing and two-grid convergence (Lemmas 4.2 and 4.3, labels lemma4.7
    and lemma4.8) for any SPD matrix A and full-column-rank prolongation P.
(5) Positive definiteness of (2/l) sum_{j=1}^l L_j^M - L_1^M, its block-diagonal counterpart, and
    2 Lcal_1 - L_1^{M+N} for all M, N, l >= 1 (Lemma 4.7, label lem4.7), plus nonnegativity of
    the symbol f_l(theta) and its vanishing at theta = pi for every even l >= 2.
(6) For the shifted-symmetric system A_h^S of size 2m + 1 = 2N - 1 (N = m + 1 >= 2,
    1 <= r <= m): symmetry, weak diagonal dominance, positive diagonal, nonpositive off-diagonal
    entries (Lemma 4.5, adddlemma4.1); SPD of A_h^S and 2 D_K - A_h^S (Lemma 4.6, cdlemma4.2);
    corrected damped Jacobi smoothing for 0 < omega <= 1 and N = 2, r = 1, omega = 1/10 witness;
    corrected approximation bound with constant 24 and N = 2, r = 1 witness; equivalence of
    Galerkin coarse correction R A P with P^T A P; and Theorem 4.1 (the1) giving
    ||S_K T_K nu||_{A_K} <= sqrt(47/48) * ||nu||_{A_K} at omega = 1/2.

Conventions: indices are 0-based (matching the parent statement), except the Cross vectors
pvec, qvec, xivec, zetavec in crossSplitFine which are 1-based on {1, ..., N_k} to match the
paper's display. In shiftedSystem m r we set m = N - 1 so the grid size is 2m + 1 = 2N - 1,
matching restriction m and prolongation m without index casts; the paper's explicit zero padding
in A = toeplitz(a_0, ..., a_r, 0_{1 x (N-r-2)}) assumes r <= N - 2, while all results here hold
for the full range 1 <= r <= N - 1 (i.e. 1 <= r <= m).

Credit: @yhay81

Not covered: the nonsymmetric indefinite systems (equations 3system and eq:nonsym system) and
their multigrid convergence (listed as open future work in Section 6), the FFT arithmetic
operation counts and storage tables of Section 3.3, full V-cycle/MGM convergence, the numerical
experiments of Section 5, the eigenvalue converse of Lemma 4.1 (xu96), and the irreducibility
criterion of Lemma 4.4 (swlemma1).
-/

namespace OMA.S_arxiv_2202_11288_c2

/-- The restriction operator of Section 3.1, from 2n + 1 fine points to n coarse points. -/
noncomputable def restriction (n : ℕ) : Matrix (Fin n) (Fin (2 * n + 1)) ℝ :=
  fun i p =>
    if p.val = 2 * i.val then 1 / 4
    else if p.val = 2 * i.val + 1 then 1 / 2
    else if p.val = 2 * i.val + 2 then 1 / 4
    else 0

/-- The prolongation operator of Section 3.1 (twice the transpose of the restriction). -/
noncomputable def prolongation (n : ℕ) : Matrix (Fin (2 * n + 1)) (Fin n) ℝ :=
  (2 : ℝ) • (restriction n).transpose

/-- The Galerkin coarse matrix of equations (14) and (18). -/
noncomputable def galerkin (n : ℕ) (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  restriction n * M * prolongation n

/-- Cross-split fine matrix of equation eq: split01 of size 2 * Nk + 1. -/
def crossSplitFine (Nk : ℕ) (a b c d : ℤ → ℝ) (pvec qvec xivec zetavec : ℕ → ℝ) (o : ℝ) :
    Matrix (Fin (2 * Nk + 1)) (Fin (2 * Nk + 1)) ℝ :=
  fun r s =>
    if r.val < Nk then
      if s.val < Nk then a ((s.val : ℤ) - (r.val : ℤ))
      else if s.val = Nk then pvec (r.val + 1)
      else b ((s.val : ℤ) - (Nk + 1 : ℤ) - (r.val : ℤ))
    else if r.val = Nk then
      if s.val < Nk then qvec (s.val + 1)
      else if s.val = Nk then o
      else zetavec (s.val - Nk)
    else
      if s.val < Nk then c ((s.val : ℤ) - ((r.val : ℤ) - (Nk + 1 : ℤ)))
      else if s.val = Nk then xivec (r.val - Nk)
      else d ((s.val : ℤ) - (r.val : ℤ))

/-- The 7 x 7 matrix displayed in Example 3.1 (label ex1) scaled by 8. -/
def example1Expected : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 6  | 0, 1 => 1  | 0, 2 => 0  | 0, 3 => 12 | 0, 4 => 16 | 0, 5 => 16 | 0, 6 => 16
    | 1, 0 => 1  | 1, 1 => 6  | 1, 2 => 1  | 1, 3 => 12 | 1, 4 => 16 | 1, 5 => 16 | 1, 6 => 16
    | 2, 0 => 0  | 2, 1 => 1  | 2, 2 => 6  | 2, 3 => 13 | 2, 4 => 16 | 2, 5 => 16 | 2, 6 => 16
    | 3, 0 => 12 | 3, 1 => 12 | 3, 2 => 13 | 3, 3 => 12 | 3, 4 => 5  | 3, 5 => 4  | 3, 6 => 4
    | 4, 0 => 16 | 4, 1 => 16 | 4, 2 => 16 | 4, 3 => 5  | 4, 4 => 6  | 4, 5 => 1  | 4, 6 => 0
    | 5, 0 => 16 | 5, 1 => 16 | 5, 2 => 16 | 5, 3 => 4  | 5, 4 => 1  | 5, 5 => 6  | 5, 6 => 1
    | 6, 0 => 16 | 6, 1 => 16 | 6, 2 => 16 | 6, 3 => 4  | 6, 4 => 0  | 6, 5 => 1  | 6, 6 => 6
    | _, _ => 0

/-- Discrete Laplacian-like Toeplitz matrix L_j^M of Lemma 4.7 (label lem4.7). -/
def laplacianLike (M j : ℕ) : Matrix (Fin M) (Fin M) ℝ :=
  fun p q =>
    if p.val = q.val then 2
    else if p.val + j = q.val ∨ q.val + j = p.val then -1
    else 0

/-- Block-diagonal discrete Laplacian-like matrix Lcal_j of Lemma 4.7 (label lem4.7). -/
def blockLaplacian (M N j : ℕ) : Matrix (Fin (M + N)) (Fin (M + N)) ℝ :=
  fun p q =>
    if p.val < M ∧ q.val < M then
      if p.val = q.val then 2
      else if p.val + j = q.val ∨ q.val + j = p.val then -1
      else 0
    else if M ≤ p.val ∧ M ≤ q.val then
      if p.val = q.val then 2
      else if p.val + j = q.val ∨ q.val + j = p.val then -1
      else 0
    else 0

/-- Toeplitz coefficients a_d of the shifted-symmetric system (equation coeeq: system1). -/
def shiftedCoeff (r : ℕ) (d : ℤ) : ℝ :=
  let k := Int.natAbs d
  if k = 0 then (12 * r : ℝ) - 2
  else if k < r then -2
  else if k = r then -1
  else 0

/-- The shifted-symmetric SPD block matrix A_h^S (equation eq: system1) with m = N - 1,
of size 2m + 1 = (N - 1) + N. -/
def shiftedSystem (m r : ℕ) : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ :=
  fun p q =>
    if p.val < m ∧ q.val < m then shiftedCoeff r ((q.val : ℤ) - (p.val : ℤ))
    else if m ≤ p.val ∧ m ≤ q.val then shiftedCoeff r ((q.val : ℤ) - (p.val : ℤ))
    else if p.val < m ∧ m ≤ q.val then
      let d : ℤ := (p.val : ℤ) - ((q.val - m : ℕ) : ℤ)
      if -(r : ℤ) ≤ d ∧ d ≤ (r : ℤ) - 1 then -4 else 0
    else
      let d : ℤ := (q.val : ℤ) - ((p.val - m : ℕ) : ℤ)
      if -(r : ℤ) ≤ d ∧ d ≤ (r : ℤ) - 1 then -4 else 0

/-- Diagonal part D of a square matrix. -/
def diagPart {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.diagonal M.diag

/-- Squared energy seminorm v^T M v. -/
def energySq {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (v : Fin k → ℝ) : ℝ :=
  dotProduct v (M.mulVec v)

/-- Weak diagonal dominance (row diagonal >= sum of absolute off-diagonal entries). -/
def isWeaklyDiagDom {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  ∀ i : Fin k, ∑ j ∈ Finset.univ.erase i, |M i j| ≤ M i i

/-- Damped Jacobi smoothing operator S_K = I - omega D^{-1} A. -/
noncomputable def jacobiStep {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (ω : ℝ)
    (v : Fin k → ℝ) : Fin k → ℝ :=
  fun i => v i - ω * (M.mulVec v i / M i i)

/-- Coarse-grid error correction operator T_K = I - P (P^T A P)^{-1} P^T A. -/
noncomputable def coarseCorr {k n : ℕ} (M : Matrix (Fin k) (Fin k) ℝ)
    (P : Matrix (Fin k) (Fin n) ℝ) (v : Fin k → ℝ) : Fin k → ℝ :=
  v - P.mulVec ((P.transpose * M * P)⁻¹.mulVec (P.transpose.mulVec (M.mulVec v)))

/-- Generating symbol f_l(theta) in the remark after Lemma 4.7. -/
noncomputable def laplacianSymbol (l : ℕ) (θ : ℝ) : ℝ :=
  (2 / (l : ℝ)) * ∑ j ∈ Finset.Icc 1 l, (2 - 2 * Real.cos ((j : ℝ) * θ)) - (2 - 2 * Real.cos θ)

theorem main :
    (∀ (n N : ℕ) (a : ℤ → ℝ) (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ),
      (∀ p q : Fin (2 * n + 1), p.val < N → q.val < N → M p q = a ((q.val : ℤ) - (p.val : ℤ))) →
      ∀ i j : Fin n, 2 * i.val + 2 < N → 2 * j.val + 2 < N →
        8 * galerkin n M i j =
          a (2 * ((j.val : ℤ) - (i.val : ℤ)) - 2) + 4 * a (2 * ((j.val : ℤ) - (i.val : ℤ)) - 1)
            + 6 * a (2 * ((j.val : ℤ) - (i.val : ℤ)))
            + 4 * a (2 * ((j.val : ℤ) - (i.val : ℤ)) + 1) + a (2 * ((j.val : ℤ) - (i.val : ℤ)) + 2))
    ∧
    (∀ (m : ℕ) (a b c d : ℤ → ℝ) (pvec qvec xivec zetavec : ℕ → ℝ) (o : ℝ),
      1 ≤ m →
      let Nk := 2 * m + 1
      let G := (8 : ℝ) • galerkin Nk (crossSplitFine Nk a b c d pvec qvec xivec zetavec o)
      (∀ i j : Fin m,
        let diff : ℤ := (j.val : ℤ) - (i.val : ℤ)
        G ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ =
          a (2 * diff - 2) + 4 * a (2 * diff - 1) + 6 * a (2 * diff)
            + 4 * a (2 * diff + 1) + a (2 * diff + 2) ∧
        G ⟨i.val, by omega⟩ ⟨m + 1 + j.val, by omega⟩ =
          b (2 * diff - 2) + 4 * b (2 * diff - 1) + 6 * b (2 * diff)
            + 4 * b (2 * diff + 1) + b (2 * diff + 2) ∧
        G ⟨m + 1 + i.val, by omega⟩ ⟨j.val, by omega⟩ =
          c (2 * diff - 2) + 4 * c (2 * diff - 1) + 6 * c (2 * diff)
            + 4 * c (2 * diff + 1) + c (2 * diff + 2) ∧
        G ⟨m + 1 + i.val, by omega⟩ ⟨m + 1 + j.val, by omega⟩ =
          d (2 * diff - 2) + 4 * d (2 * diff - 1) + 6 * d (2 * diff)
            + 4 * d (2 * diff + 1) + d (2 * diff + 2)) ∧
      (∀ i : Fin m,
        let ii : ℕ := i.val + 1
        G ⟨i.val, by omega⟩ ⟨m, by omega⟩ =
          (a ((Nk : ℤ) - 2 * ii + 1) + 2 * a ((Nk : ℤ) - 2 * ii) + a ((Nk : ℤ) - 2 * ii - 1))
            + 2 * (pvec (2 * ii - 1) + 2 * pvec (2 * ii) + pvec (2 * ii + 1))
            + (b (-2 * (ii : ℤ) + 2) + 2 * b (-2 * (ii : ℤ) + 1) + b (-2 * (ii : ℤ))) ∧
        G ⟨m, by omega⟩ ⟨i.val, by omega⟩ =
          (a (-(Nk : ℤ) + 2 * ii - 1) + 2 * a (-(Nk : ℤ) + 2 * ii) + a (-(Nk : ℤ) + 2 * ii + 1))
            + 2 * (qvec (2 * ii - 1) + 2 * qvec (2 * ii) + qvec (2 * ii + 1))
            + (c (2 * (ii : ℤ) - 2) + 2 * c (2 * (ii : ℤ) - 1) + c (2 * (ii : ℤ))) ∧
        G ⟨m + 1 + i.val, by omega⟩ ⟨m, by omega⟩ =
          (c ((Nk : ℤ) - 2 * ii + 1) + 2 * c ((Nk : ℤ) - 2 * ii) + c ((Nk : ℤ) - 2 * ii - 1))
            + 2 * (xivec (2 * ii - 1) + 2 * xivec (2 * ii) + xivec (2 * ii + 1))
            + (d (-2 * (ii : ℤ) + 2) + 2 * d (-2 * (ii : ℤ) + 1) + d (-2 * (ii : ℤ))) ∧
        G ⟨m, by omega⟩ ⟨m + 1 + i.val, by omega⟩ =
          (b (-(Nk : ℤ) + 2 * ii - 1) + 2 * b (-(Nk : ℤ) + 2 * ii) + b (-(Nk : ℤ) + 2 * ii + 1))
            + 2 * (zetavec (2 * ii - 1) + 2 * zetavec (2 * ii) + zetavec (2 * ii + 1))
            + (d (2 * (ii : ℤ) - 2) + 2 * d (2 * (ii : ℤ) - 1) + d (2 * (ii : ℤ)))) ∧
      G ⟨m, by omega⟩ ⟨m, by omega⟩ =
        (a 0 + 2 * pvec Nk + b (1 - (Nk : ℤ)))
          + 2 * (qvec Nk + 2 * o + zetavec 1)
          + (c ((Nk : ℤ) - 1) + 2 * xivec 1 + d 0))
    ∧
    (let z : ℤ → ℝ := fun _ => 0
     let zN : ℕ → ℝ := fun _ => 0
     let δ0 : ℤ → ℝ := fun t => if t = 0 then 1 else 0
     let δ3 : ℕ → ℝ := fun t => if t = 3 then 1 else 0
     ((8 : ℝ) • galerkin 3 (crossSplitFine 3 δ0 z z z zN zN zN zN 0)) ⟨0, by omega⟩ ⟨1, by omega⟩ ≠
       (δ0 1 + 2 * δ0 0 + δ0 (-1)) + 2 * (zN 1 + 2 * zN 2 + zN 3) + (z 0 + 2 * z (-1) + z (-2)) ∧
     ((8 : ℝ) • galerkin 3 (crossSplitFine 3 δ0 z z z zN zN zN zN 0)) ⟨1, by omega⟩ ⟨0, by omega⟩ ≠
       (δ0 (-1) + 2 * δ0 0 + δ0 1) + 2 * (zN 1 + 2 * zN 2 + zN 3) + (z 0 + 2 * z 1 + z 2) ∧
     ((8 : ℝ) • galerkin 3 (crossSplitFine 3 z z z z δ3 zN zN zN 0)) ⟨1, by omega⟩ ⟨1, by omega⟩ ≠
       (z 0 + 2 * δ3 2 + z (-1)) + 2 * (zN 2 + 2 * (0 : ℝ) + zN 1) + (z 1 + 2 * zN 1 + z 0) ∧
     ((8 : ℝ) • galerkin 3 (crossSplitFine 3 z z δ0 z zN zN zN zN 0)) ⟨2, by omega⟩ ⟨1, by omega⟩ ≠
       (δ0 1 + 2 * δ0 0 + δ0 (-1)) + 2 * (zN 1 + 2 * zN 2 + zN 3) + (z 0 + 2 * z (-1) + z (-2)) ∧
     ((8 : ℝ) • galerkin 3 (crossSplitFine 3 z δ0 z z zN zN zN zN 0)) ⟨1, by omega⟩ ⟨2, by omega⟩ ≠
       (δ0 (-1) + 2 * δ0 0 + δ0 1) + 2 * (zN 1 + 2 * zN 2 + zN 3) + (z 0 + 2 * z 1 + z 2))
    ∧
    ((8 : ℝ) • galerkin 7
      (fun r s => if (r.val < 7) ≠ (s.val < 7) then 1 else if r.val = s.val then 1 else 0) =
      example1Expected)
    ∧
    (∀ (k n : ℕ) (A : Matrix (Fin k) (Fin k) ℝ) (η₀ ω η : ℝ),
      A.PosDef → 0 < η₀ → 0 < ω → ω < 2 / η₀ → η ≤ ω * (2 - ω * η₀) →
      (∀ z : Fin k → ℝ, energySq A z ≤ η₀ * energySq (diagPart A) z) →
      (∀ ν : Fin k → ℝ,
        energySq A (jacobiStep A ω ν) ≤
          energySq A ν - η * ∑ i : Fin k, (A.mulVec ν i) ^ 2 / A i i) ∧
      (∀ (P : Matrix (Fin k) (Fin n) ℝ) (μ : ℝ),
        Function.Injective P.mulVec → 0 < η → 0 < μ →
        (∀ ν : Fin k → ℝ, ∃ v : Fin n → ℝ, energySq (diagPart A) (ν - P.mulVec v) ≤ μ * energySq A ν) →
        ((∃ ν : Fin k → ℝ, coarseCorr A P ν ≠ 0) → η ≤ μ) ∧
        (∀ ν : Fin k → ℝ,
          Real.sqrt (energySq A (jacobiStep A ω (coarseCorr A P ν))) ≤
            Real.sqrt (1 - η / μ) * Real.sqrt (energySq A ν))))
    ∧
    ((∀ M l : ℕ, 1 ≤ M → 1 ≤ l →
        ((2 / (l : ℝ)) • ∑ j ∈ Finset.Icc 1 l, laplacianLike M j - laplacianLike M 1).PosDef) ∧
     (∀ M N l : ℕ, 1 ≤ M → 1 ≤ N → 1 ≤ l →
        ((2 / (l : ℝ)) • ∑ j ∈ Finset.Icc 1 l, blockLaplacian M N j - blockLaplacian M N 1).PosDef) ∧
     (∀ M N : ℕ, 1 ≤ M → 1 ≤ N →
        ((2 : ℝ) • blockLaplacian M N 1 - laplacianLike (M + N) 1).PosDef) ∧
     (∀ l : ℕ, 1 ≤ l → ∀ θ : ℝ, 0 ≤ laplacianSymbol l θ) ∧
     (∀ l : ℕ, 1 ≤ l → Even l → laplacianSymbol l Real.pi = 0))
    ∧
    (∀ m r : ℕ, 1 ≤ r → r ≤ m →
      let A := shiftedSystem m r
      let P := prolongation m
      let R := restriction m
      A.IsSymm ∧
      isWeaklyDiagDom A ∧
      (∀ i : Fin (2 * m + 1), 0 < A i i) ∧
      (∀ i j : Fin (2 * m + 1), i ≠ j → A i j ≤ 0) ∧
      A.PosDef ∧
      ((2 : ℝ) • diagPart A - A).PosDef ∧
      (∀ ω : ℝ, 0 < ω → ω ≤ 1 → ∀ ν : Fin (2 * m + 1) → ℝ,
        energySq A (jacobiStep A ω ν) ≤
          energySq A ν - ω * (2 - 2 * ω) * ∑ i : Fin (2 * m + 1), (A.mulVec ν i) ^ 2 / A i i) ∧
      (∀ ν : Fin (2 * m + 1) → ℝ,
        ∃ v : Fin m → ℝ, energySq (diagPart A) (ν - P.mulVec v) ≤ 24 * energySq A ν) ∧
      (∀ ν : Fin (2 * m + 1) → ℝ,
        P.mulVec ((galerkin m A)⁻¹.mulVec (R.mulVec (A.mulVec ν))) =
          P.mulVec ((P.transpose * A * P)⁻¹.mulVec (P.transpose.mulVec (A.mulVec ν)))) ∧
      (∀ ν : Fin (2 * m + 1) → ℝ,
        Real.sqrt (energySq A (jacobiStep A (1 / 2) (coarseCorr A P ν))) ≤
          Real.sqrt (47 / 48) * Real.sqrt (energySq A ν)) ∧
      Real.sqrt (47 / 48) < 1)
    ∧
    (let A := shiftedSystem 1 1
     let e0 : Fin 3 → ℝ := fun i => if i.val = 0 then 1 else 0
     energySq A e0 - (1 / 2 : ℝ) * ∑ i : Fin 3, (A.mulVec e0 i) ^ 2 / A i i <
       energySq A (jacobiStep A (1 / 10) e0) ∧
     ∀ v : Fin 1 → ℝ,
       (1 / 24 : ℝ) * energySq A e0 < energySq (diagPart A) (e0 - (prolongation 1).mulVec v)) := by
  sorry

end OMA.S_arxiv_2202_11288_c2
