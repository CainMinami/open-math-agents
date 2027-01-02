-- corrects: mo-164353-c2
import Mathlib

/-!
Source: https://mathoverflow.net/questions/164353/polynomial-upper-and-lower-bounds

The source question asks for an algorithm or approximation scheme that, given a
smooth function `f` on `[a, b]` with a bounded positive-order derivative on
`[a, b]`, finds degree-`d` polynomials `l` and `u` with `l < f < u` on `[a, b]`
minimizing the sup-norm approximation error.

The sampled minimax and constant-shift formulation in `mo-164353-c2` leaves the
mesh spacing `δ`, the finite grid `S`, and the sampled minimax fit existential,
without using the derivative bound or specifying an effective procedure. Here
the midpoint shift and separate one-sided `OptimalWithin` comparison follow
`mo-164353-c2`, while `run` gives an explicit finite-step procedure using only
point evaluations of `f` on `[a, b]` and the `(k + 1)`-th derivative bound `M`
for any `f` that is `ContDiffOn ℝ (k + 1) f (Set.Icc a b)`:
1. Compute an explicit first-derivative bound `slope` on `[a, b]` from `k + 1`
   Lagrange interpolation samples of `f` on `[a, b]` and `M`, without requiring
   global smoothness or endpoint derivative values.
2. Compute an explicit uniform sampling grid size `count` and minimize the
   sampled sup-norm error over a bounded finite lattice in Lagrange coordinates.
3. Shift the minimizer to produce strict degree-`d` bounds `l < f < u` within
   additive tolerance `ε` of each one-sided infimum separately.
-/

namespace OMA.S_mo_164353_c3

open Polynomial

noncomputable section

def node (a b : ℝ) (n : ℕ) (i : ℕ) : ℝ :=
  a + ((i : ℝ) / n) * (b - a)

def anchor (a b : ℝ) (d : ℕ) (i : Fin (d + 1)) : ℝ :=
  node a b (d + 1) i

def basis (a b : ℝ) (d : ℕ) (i : Fin (d + 1)) : ℝ[X] :=
  Lagrange.basis Finset.univ (anchor a b d) i

def poly (a b : ℝ) (d : ℕ) (v : Fin (d + 1) → ℝ) : ℝ[X] :=
  Lagrange.interpolate Finset.univ (anchor a b d) v

def radius (a b : ℝ) : ℝ := max |a| |b|

def valueBound (R : ℝ) (p : ℝ[X]) : ℝ :=
  ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i| * R ^ i

def basisBound (a b : ℝ) (d : ℕ) : ℝ :=
  ∑ i, valueBound (radius a b) (basis a b d i)

def derivativeBound (a b : ℝ) (d : ℕ) : ℝ :=
  ∑ i, valueBound (radius a b) (basis a b d i).derivative

/-- Explicit bound on the first derivative of `f` on `[a, b]` from `k + 1`
Lagrange samples of `f` on `[a, b]` and a bound `M` on the `(k + 1)`-th
derivative on `[a, b]`. -/
def slope (f : ℝ → ℝ) (a b : ℝ) (k : ℕ) (M : ℝ) : ℝ :=
  let P := poly a b k (fun i => f (anchor a b k i))
  valueBound (radius a b) P.derivative + (b - a) ^ k * M

def increment (a b : ℝ) (d : ℕ) (ε : ℝ) : ℝ :=
  ε / (16 * (1 + basisBound a b d))

def count (a b : ℝ) (d : ℕ) (ε L B : ℝ) : ℕ :=
  ⌈8 * (b - a) * (L + (2 * B + increment a b d ε) * derivativeBound a b d) / ε⌉₊ + 1

def tuples (m : ℕ) : (n : ℕ) → List (Fin n → Fin m)
  | 0 => [Fin.elim0]
  | n + 1 => (List.finRange m).flatMap fun j => (tuples m n).map (Fin.cons j)

def lattice (a b : ℝ) (d : ℕ) (ε B : ℝ) : List ℝ[X] :=
  let η := increment a b d ε
  (tuples (⌈4 * B / η⌉₊ + 1) (d + 1)).map fun v =>
    poly a b d fun i => (v i : ℕ) * η - 2 * B

def score (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) (p : ℝ[X]) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty (α := Fin (n + 1))) fun i =>
    |f (node a b n i) - p.eval (node a b n i)|

def pick (cost : ℝ[X] → ℝ) (fallback : ℝ[X]) : List ℝ[X] → ℝ[X]
  | [] => fallback
  | p :: ps =>
    let q := pick cost fallback ps
    if cost p ≤ cost q then p else q

def shifted (p : ℝ[X]) (s : ℝ) : ℝ[X] × ℝ[X] := (p - C s, p + C s)

def run (f : ℝ → ℝ) (a b : ℝ) (k d : ℕ) (M ε : ℝ) :
    ℝ[X] × ℝ[X] :=
  if a < b then
    let L := slope f a b k M
    let B := |f a| + (b - a) * L
    let n := count a b d ε L B
    let cost := score f a b n
    let p := pick cost 0 (lattice a b d ε B)
    shifted p (cost p + ε / 4)
  else shifted (C (f a)) (ε / 2)

def OptimalWithin (f : ℝ → ℝ) (a b : ℝ) (d : ℕ) (ε : ℝ) (l u : ℝ[X]) : Prop :=
  l.natDegree ≤ d ∧ u.natDegree ≤ d ∧
  (∀ x ∈ Set.Icc a b, l.eval x < f x ∧ f x < u.eval x) ∧
  ∀ q : ℝ[X], q.natDegree ≤ d → ∀ E : ℝ, 0 ≤ E →
    ((∀ x ∈ Set.Icc a b, q.eval x ≤ f x ∧ f x - q.eval x ≤ E) →
      ∀ x ∈ Set.Icc a b, f x - l.eval x ≤ E + ε) ∧
    ((∀ x ∈ Set.Icc a b, f x ≤ q.eval x ∧ q.eval x - f x ≤ E) →
      ∀ x ∈ Set.Icc a b, u.eval x - f x ≤ E + ε)

theorem main :
    ∀ (f : ℝ → ℝ) (a b : ℝ), a ≤ b → ∀ (k d : ℕ),
    ContDiffOn ℝ (k + 1) f (Set.Icc a b) →
    ∀ (M ε : ℝ), 0 ≤ M → 0 < ε →
    (∀ x ∈ Set.Icc a b, |iteratedDerivWithin (k + 1) f (Set.Icc a b) x| ≤ M) →
    let out := run f a b k d M ε
    OptimalWithin f a b d ε out.1 out.2 := by sorry

end

end OMA.S_mo_164353_c3
