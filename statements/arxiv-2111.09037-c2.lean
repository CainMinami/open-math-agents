-- corrects: arxiv-2111.09037
import Mathlib

/-!
# Non-backtracking matrices: parent criterion, P-symmetry, Schur complement, corrected bounds, and K_4 / C_4 counterexamples

Source: https://arxiv.org/abs/2111.09037 (Leo Torres, *The Perron non-backtracking eigenvalue
after node addition*, `main.tex`).

Parent issue: `statements/arxiv-2111.09037.lean` (flagged `2026-12-13` in `open_review.json`)
states only the generic rank criterion for diagonalizability of the Hashimoto matrix
`transition G` (squarefree minimal polynomial rewritten via walk-count tables), node-addition
monotonicity of `perron`, and the Gelfand-style row-sum upper bound. It omits the paper's
structural results (Sections 3, 4, and 6) and does not examine the published proof steps
where errors occur.

Convention note: following the parent statement, `transition G e f` is `1` when
`e.snd = f.fst ∧ e.fst ≠ f.snd`, which is the transpose of `main.tex` equation `(eqn:def-b)`.
Accordingly `Bᵀ = P * B * P` holds identically, `X = D * F * E` has entry
`X (i → j) (k → l) = a_{cj} a_{ck} (1 - δ_{jk})`, and for any `P`-orthonormal factorization
`B = R * Λ * L` with `L = Rᵀ * P`, the transposed factorization `Bᵀ = (P * R) * Λ * (L * P)`
yields the identical matrix `(L * P) * (P * X * P) * (P * R) = L * X * R`.

What is stated here (in `theorem main`):
1. Parent statement verbatim: complex diagonalizability iff `(openCounts G).rank = (closedCounts G).rank`,
   plus node-addition monotonicity `perron G ≤ perron H` and the `k`-step row-sum upper bound.
2. Lemma 1 (`lem:left-right`, items 1–3): for the orientation-reversal involution `revMat G`,
   `P^2 = 1`, `Pᵀ = P`, `Bᵀ = P * B * P`, `B v = λ v ↔ vᵀ P B = λ vᵀ P`, and
   `P`-orthogonality of eigenvectors with distinct eigenvalues.
3. Corrected `eqn:pm1` characterization of `±1` eigenvectors for any finite simple graph
   (stated in terms of `outSum v w = ∑ e : G.Dart, if e.fst = w then v e else 0`):
   `B v = v ↔ ∀ e, outSum v e.snd = v e + v e.symm`,
   `B v = -v ↔ ∀ e, outSum v e.snd = v e.symm - v e`;
   for connected graphs with `|Dart(G)| ≠ 2|V|` (excluding cycles), the `+1` equation in
   `main.tex` `eqn:pm1` holds (`outSum = 0` and `v e + v e.symm = 0`), and for connected graphs
   containing an odd closed walk, the `-1` equation holds (`outSum = 0` and `v e = v e.symm`).
   (Note `main.tex` `eqn:pm1` also omits `= 0` in the printed sum conditions.)
4. Section 4 block decomposition and Schur complement (`eqn:def-x`, `eqn:schur`, `eqn:yx`)
   for any `H : SimpleGraph (Option V)` extending `G` with new vertex `none` of degree `d`:
   `F^2 = 0`, `D * E = 0`, exact entry formula for `X = D * F * E`, the exact entry-sum
   identity `1ᵀ X 1 = (∑ j, a_{cj} deg_G j)^2 - ∑ j, a_{cj} deg_G j^2`, and for every `t ≠ 0`,
   `det(B_H - t I) = t^{2d} det(B_G - t I + X / t^2)`, and when `det(B_G - t I) ≠ 0`,
   `det(B_H - t I) = t^{2d} det(B_G - t I) det(I + (B_G - t I)⁻¹ X / t^2)`.
5. Corrected Theorem 3 (`thm:bound`, with `γ ≤ ‖λ₁ - λⱼ‖` for `j ≠ j₁`, replacing the
   source typo `γ = max_i |λ₁ - λᵢ|`): for any diagonalizable `B = R * Λ * L` (`R * L = 1`)
   with `λ_{j₁} > 0`, `∀ j ≠ j₁, (λ j).re ≤ λ_{j₁}` and `0 < γ ≤ ‖λ_{j₁} - λ j‖`,
   and `t_c = λ_{j₁} + ε_c` (`ε_c > 0`) such that `-t_c^2` is an eigenvalue of `Y(t_c) * X`,
   `ε_c ≤ max (‖L * X * R‖₂ / λ_{j₁}^2) (√(‖L * X * R‖₂ / γ) - λ_{j₁})`, where `‖·‖₂` is the
   Euclidean operator norm (`opNorm` on `EuclideanSpace ℂ`).
6. Exact `K_4` refutation of Proposition `pro:bound-x` (`eqn:main-bound`): on the complete
   graph `K_4` (connected, minimum degree `3`) with added vertex `none` adjacent to `{0, 1}`
   (`d = 2`, `1ᵀ X 1 = 18`), `B` is diagonalizable with `R * L = 1`, `L = Rᵀ * P`,
   `Rᵀ * P * R = 1`, and `‖L * X * R‖₂` is unbounded over such factorizations (for every
   `C : ℝ` there exists a valid `(R, L, Λ)` with `C < ‖L * X * R‖₂`, and in particular
   `18 < ‖L * X * R‖₂`). The source proof's step `eqn:real-part` expands a unit vector `x`
   in the non-orthogonal basis of columns of `L` without bounding the coefficient norm.
7. Exact `C_4` counterexamples to `lem:yx-negative`'s irreducibility claim (`main.tex` L334)
   and to `eqn:pm1` for bipartite graphs: `C_4` is connected with minimum degree `2`, yet
   there exist darts `e₁, e₂` with `walks C4 k e₁ e₂ = 0` for all `k`, and there exist
   `±1` eigenvectors violating `v e + v e.symm = 0` and `v e = v e.symm`.

Not covered: the open question asking for necessary and sufficient structural conditions on
a graph for its non-backtracking matrix to be diagonalizable (or for `Rᵀ * P * R = 1`);
Theorem 2 (`thm:interlacing`, Perron-eigenvalue strict increase via Perron-Frobenius and
isolated Gershgorin disks); and the induced `ℓ_p` norm version of `thm:bound` for general
`1 ≤ p ≤ ∞` (stated here for `p = 2`).

Credit: @mushfique-dgist, @yhay81.
-/

namespace OMA.S_arxiv_2111_09037_c2

open scoped ENNReal BigOperators Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The Hashimoto matrix indexed by oriented edges. -/
def transition : Matrix G.Dart G.Dart ℕ :=
  fun e f => if e.snd = f.fst ∧ e.fst ≠ f.snd then 1 else 0

/-- Complex Hashimoto matrix. -/
def transitionC : Matrix G.Dart G.Dart ℂ :=
  (transition G).map (Nat.castRingHom ℂ)

/-- Use the complex spectrum, including when the transition matrix is defective. -/
noncomputable def perron : ℝ≥0∞ :=
  spectralRadius ℂ (transitionC G)

/-- Number of ways to go from dart e to dart f in k non-backtracking transitions. -/
def walks : ℕ → G.Dart → G.Dart → ℕ
  | 0, e, f => if e = f then 1 else 0
  | k + 1, e, f => ∑ g : G.Dart,
      if g.snd = f.fst ∧ g.fst ≠ f.snd then walks k e g else 0

/-- Columns record counts at each length for each ordered pair of endpoints. -/
def openCounts : Matrix (G.Dart × G.Dart) (Fin (Fintype.card G.Dart)) ℂ :=
  fun ef k => walks G k ef.1 ef.2

/-- The Hankel matrix of closed walk counts. The initial dart is distinguished. -/
def closedCounts : Matrix (Fin (Fintype.card G.Dart)) (Fin (Fintype.card G.Dart)) ℂ :=
  fun i j => ∑ e : G.Dart, (walks G (i.val + j.val) e e : ℂ)

/-- The orientation-reversal permutation matrix `P`. -/
def revMat : Matrix G.Dart G.Dart ℂ :=
  fun e f => if e.symm = f then 1 else 0

/-- Sum of entries of `v` over darts leaving vertex `u`. -/
def outSum (v : G.Dart → ℂ) (u : V) : ℂ :=
  ∑ e : G.Dart, if e.fst = u then v e else 0

/-- Predicate that `G` contains an odd closed walk (equivalently non-bipartite
for nonempty connected graphs). -/
def HasOddCycle : Prop :=
  ∃ (v : V) (p : G.Walk v v), Odd p.length

/-- New darts of `H : SimpleGraph (Option V)` incident to `none`. -/
abbrev NewDart {V : Type*} (H : SimpleGraph (Option V)) :=
  {e : H.Dart // e.fst = none ∨ e.snd = none}

/-- Embed a dart of `G` into a dart of `H` extending `G` on `some '' Set.univ`. -/
def liftDart {V : Type*} {G : SimpleGraph V} {H : SimpleGraph (Option V)}
    (hext : ∀ u v, H.Adj (some u) (some v) ↔ G.Adj u v) (e : G.Dart) : H.Dart :=
  ⟨(some e.fst, some e.snd), (hext e.fst e.snd).mpr e.adj⟩

/-- Upper-right block `D` of the Hashimoto matrix of `H`. -/
def blockD {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (H : SimpleGraph (Option V)) [DecidableRel H.Adj]
    (hext : ∀ u v, H.Adj (some u) (some v) ↔ G.Adj u v) : Matrix G.Dart (NewDart H) ℂ :=
  fun e y => transitionC H (liftDart hext e) y.1

/-- Lower-left block `E` of the Hashimoto matrix of `H`. -/
def blockE {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (H : SimpleGraph (Option V)) [DecidableRel H.Adj]
    (hext : ∀ u v, H.Adj (some u) (some v) ↔ G.Adj u v) : Matrix (NewDart H) G.Dart ℂ :=
  fun y e => transitionC H y.1 (liftDart hext e)

/-- Lower-right block `F` of the Hashimoto matrix of `H`. -/
def blockF {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph (Option V)) [DecidableRel H.Adj] : Matrix (NewDart H) (NewDart H) ℂ :=
  fun y z => transitionC H y.1 z.1

/-- The perturbation matrix `X = D * F * E`. -/
def blockX {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (H : SimpleGraph (Option V)) [DecidableRel H.Adj]
    (hext : ∀ u v, H.Adj (some u) (some v) ↔ G.Adj u v) : Matrix G.Dart G.Dart ℂ :=
  blockD H hext * blockF H * blockE H hext

/-- Euclidean (`ℓ_2`) induced operator norm of a complex square matrix. -/
noncomputable def matOpNorm2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) : ℝ :=
  ‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖

/-- Complete graph `K_4` on `Fin 4`. -/
def graphK4 : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

instance instDecidableRelGraphK4 : DecidableRel graphK4.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v))

/-- `K_4` with a new vertex `none` adjacent to `{0, 1}` (degree 2). -/
def graphK4Plus : SimpleGraph (Option (Fin 4)) where
  Adj x y := match x, y with
    | some u, some v => u ≠ v
    | none, some u => u = 0 ∨ u = 1
    | some u, none => u = 0 ∨ u = 1
    | none, none => False
  symm := ⟨fun x y => by
    cases x <;> cases y <;> simp [ne_comm]⟩
  loopless := ⟨fun x => by cases x <;> simp⟩

instance instDecidableRelGraphK4Plus : DecidableRel graphK4Plus.Adj := fun x y => by
  cases x <;> cases y <;> dsimp [graphK4Plus] <;> infer_instance

/-- The 4-cycle `C_4` on `Fin 4`. -/
def graphC4 : SimpleGraph (Fin 4) where
  Adj u v := (u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u => by omega⟩

instance instDecidableRelGraphC4 : DecidableRel graphC4.Adj := fun u v =>
  inferInstanceAs (Decidable ((u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val))

theorem main :
    /- (1) Parent statement verbatim -/
    ((∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ((⨆ z : ℂ, Module.End.eigenspace (transitionC G).toLin' z) = ⊤) ↔
        (openCounts G).rank = (closedCounts G).rank) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      (H : SimpleGraph (Option V)) [DecidableRel G.Adj] [DecidableRel H.Adj],
      (∀ u v, H.Adj (some u) (some v) ↔ G.Adj u v) →
      perron G ≤ perron H ∧ ∀ k : ℕ, 0 < k →
        perron H ≤ (↑(Finset.univ.sup (fun e : H.Dart => ∑ f : H.Dart, walks H k e f)) :
          ℝ≥0∞) ^ (1 / (k : ℝ)))) ∧
    /- (2) Lemma 1 (lem:left-right): P-symmetry and P-orthogonality -/
    (∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      let B := transitionC G
      let P := revMat G
      P * P = 1 ∧ Pᵀ = P ∧ P * Pᵀ = 1 ∧ Bᵀ = P * B * P ∧
      (∀ (lam : ℂ) (v : G.Dart → ℂ),
        B.mulVec v = lam • v ↔ (P.mulVec v) ᵥ* B = lam • (P.mulVec v)) ∧
      (∀ (lam mu : ℂ) (v u : G.Dart → ℂ),
        lam ≠ mu → B.mulVec v = lam • v → B.mulVec u = mu • u →
          dotProduct v (P.mulVec u) = 0)) ∧
    /- (3) Exact ±1 eigenvector equations (general, non-cycle, and non-bipartite connected case) -/
    (∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      let B := transitionC G
      (∀ v : G.Dart → ℂ,
        B.mulVec v = v ↔ ∀ e : G.Dart, outSum G v e.snd = v e + v e.symm) ∧
      (∀ v : G.Dart → ℂ,
        B.mulVec v = -v ↔ ∀ e : G.Dart, outSum G v e.snd = v e.symm - v e) ∧
      (G.Connected → Fintype.card G.Dart ≠ 2 * Fintype.card V →
        ∀ v : G.Dart → ℂ,
          B.mulVec v = v ↔ (∀ u : V, outSum G v u = 0) ∧ (∀ e : G.Dart, v e + v e.symm = 0)) ∧
      (G.Connected → HasOddCycle G →
        ∀ v : G.Dart → ℂ,
          B.mulVec v = -v ↔ (∀ u : V, outSum G v u = 0) ∧ (∀ e : G.Dart, v e = v e.symm))) ∧
    /- (4) Section 4 block identities, X entry formula, X-degree sum, and Schur complement -/
    (∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      (H : SimpleGraph (Option V)) [DecidableRel G.Adj] [DecidableRel H.Adj]
      (hext : ∀ u v, H.Adj (some u) (some v) ↔ G.Adj u v),
      let D := blockD H hext
      let E := blockE H hext
      let F := blockF H
      let X := blockX H hext
      let d := (Finset.univ.filter fun u : V => H.Adj none (some u)).card
      F * F = 0 ∧ D * E = 0 ∧
      (∀ e f : G.Dart,
        X e f = if H.Adj none (some e.snd) ∧ H.Adj none (some f.fst) ∧ e.snd ≠ f.fst
          then 1 else 0) ∧
      (∑ e : G.Dart, ∑ f : G.Dart, X e f =
        ((∑ u : V, if H.Adj none (some u) then (G.degree u : ℂ) else 0) ^ 2 -
          ∑ u : V, if H.Adj none (some u) then (G.degree u : ℂ) ^ 2 else 0)) ∧
      (∀ t : ℂ, t ≠ 0 →
        (transitionC H - t • (1 : Matrix H.Dart H.Dart ℂ)).det =
          t ^ (2 * d) * (transitionC G - t • 1 + (t ^ 2)⁻¹ • X).det) ∧
      (∀ t : ℂ, t ≠ 0 → (transitionC G - t • (1 : Matrix G.Dart G.Dart ℂ)).det ≠ 0 →
        (transitionC H - t • (1 : Matrix H.Dart H.Dart ℂ)).det =
          t ^ (2 * d) * (transitionC G - t • 1).det *
            (1 + (t ^ 2)⁻¹ • ((transitionC G - t • 1)⁻¹ * X)).det)) ∧
    /- (5) Corrected Theorem 3 (thm:bound) in the Euclidean operator norm -/
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
      (R L X : Matrix ι ι ℂ) (lam : ι → ℂ) (j1 : ι) (lam1 eps gam : ℝ),
      R * L = 1 → 0 < lam1 → 0 < eps → 0 < gam →
      lam j1 = (lam1 : ℂ) →
      (∀ j : ι, j ≠ j1 → (lam j).re ≤ lam1 ∧ gam ≤ ‖(lam1 : ℂ) - lam j‖) →
      (∃ v : ι → ℂ, v ≠ 0 ∧
        (R * Matrix.diagonal (fun j => (lam j - ((lam1 + eps : ℝ) : ℂ))⁻¹) * L * X).mulVec v =
          (-(((lam1 + eps : ℝ) : ℂ) ^ 2)) • v) →
      eps ≤ max (matOpNorm2 (L * X * R) / lam1 ^ 2)
        (Real.sqrt (matOpNorm2 (L * X * R) / gam) - lam1)) ∧
    /- (6) K_4 refutation of Proposition pro:bound-x (eqn:main-bound): unbounded ||LXR||_2 -/
    (let hext : ∀ u v : Fin 4, graphK4Plus.Adj (some u) (some v) ↔ graphK4.Adj u v :=
      fun _ _ => Iff.rfl
     let B := transitionC graphK4
     let P := revMat graphK4
     let X := blockX graphK4Plus hext
     graphK4.Connected ∧ (∀ u : Fin 4, 3 ≤ graphK4.degree u) ∧
     (∑ e : graphK4.Dart, ∑ f : graphK4.Dart, X e f = (18 : ℂ)) ∧
     (∀ C : ℝ, ∃ (R L : Matrix graphK4.Dart graphK4.Dart ℂ) (lam : graphK4.Dart → ℂ),
       R * L = 1 ∧ L = Rᵀ * P ∧ Rᵀ * P * R = 1 ∧ B = R * Matrix.diagonal lam * L ∧
       C < matOpNorm2 (L * X * R))) ∧
    /- (7) C_4 counterexamples to lem:yx-negative L334 and bipartite eqn:pm1 -/
    (graphC4.Connected ∧ (∀ u : Fin 4, graphC4.degree u = 2) ∧
     (∃ e1 e2 : graphC4.Dart, ∀ k : ℕ, walks graphC4 k e1 e2 = 0) ∧
     (∃ v : graphC4.Dart → ℂ, v ≠ 0 ∧ (transitionC graphC4).mulVec v = v ∧
       ∃ e : graphC4.Dart, v e + v e.symm ≠ 0) ∧
     (∃ v : graphC4.Dart → ℂ, v ≠ 0 ∧ (transitionC graphC4).mulVec v = -v ∧
       ∃ e : graphC4.Dart, v e ≠ v e.symm)) := by
  sorry

end OMA.S_arxiv_2111_09037_c2
