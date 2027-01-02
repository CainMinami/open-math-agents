-- corrects: mo-353308-c2
import Mathlib

/-!
# Counting connected unlabeled simple graphs by maximum degree

Source: https://mathoverflow.net/questions/353308

The MathOverflow question asks for a formula or generating function for the number
$c_D(n)$ of connected simple graphs on $n$ unlabeled vertices whose maximum degree is
$D$ (equivalently, the number $c_{\le D}(n)$ with maximum degree at most $D$), valid
for all $n$ and $D$, without listing all graphs.

The previous edition `mo-353308-c2` (from which the `isoRel` and `Unlabelled`
quotient definitions below are reused) only certified an edge-by-edge enumeration of
isomorphism classes of graphs rather than providing a formula or generating function.

This edition states an explicit, graph-free algebraic formula and generating-function
identity valid for all `n` and `D`:
1. For all unlabeled simple graphs on `n` vertices of maximum degree `≤ D`, the count
   equals the Pólya cycle-index sum `allGraphCountQ D n` over partitions
   `p : Nat.Partition n`, where each cycle type contributes the sum of degree-`≤ D`
   coefficients of the explicit multivariate degree-tracking polynomial `cyclePoly`,
   divided by the centralizer size `centralizerSize p`.
2. For connected unlabeled simple graphs of maximum degree `≤ D`, the count equals the
   Möbius-inverted Euler transform `connGraphCountLeQ D n` of `allGraphCountQ D`.
3. For connected unlabeled simple graphs of maximum degree `= D`, the count equals
   `connGraphCountEqQ D n`, the first difference in `D`.
4. The formal power series `allGraphSeries D` and `connGraphSeries D` satisfy the
   Pólya–Euler exponential generating function identity
   `allGraphSeries D = (PowerSeries.exp ℚ).subst (polyaLogSeries D)`, where
   `polyaLogSeries D` is $\sum_{k \ge 1} F_{\le D}(x^k) / k$.
-/

namespace OMA.S_mo_353308_c3

open SimpleGraph

def isoRel (n : ℕ) : Setoid (SimpleGraph (Fin n)) where
  r G H := Nonempty (G ≃g H)
  iseqv := ⟨fun _ => ⟨.refl⟩, fun ⟨f⟩ => ⟨f.symm⟩, fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩⟩

abbrev Unlabelled (n : ℕ) := Quotient (isoRel n)

/-- The centralizer size $z_\lambda = \prod_i \lambda_i \cdot \prod_k m_k(\lambda)!$
of a permutation with cycle-length partition `p`. -/
def centralizerSize {n : ℕ} (p : n.Partition) : ℕ :=
  p.parts.prod * ∏ k ∈ p.parts.toFinset, (p.parts.count k).factorial

/-- The degree-refining cycle polynomial $P_c(z_1, \dots, z_r)$ for a list of
positive cycle lengths `c`: the coefficient of $\prod_i z_i^{d_i}$ counts
simple graphs invariant under a permutation of cycle lengths `c` in which every
vertex of the $i$-th cycle has degree $d_i$. -/
noncomputable def cyclePoly (c : List ℕ) : MvPolynomial (Fin c.length) ℕ :=
  (∏ i : Fin c.length,
    (1 + (MvPolynomial.X i) ^ 2) ^ ((c.get i - 1) / 2) *
    (1 + MvPolynomial.X i) ^ (if c.get i % 2 = 0 then 1 else 0)) *
  ∏ i : Fin c.length, ∏ j ∈ Finset.univ.filter (i < ·),
    (1 + (MvPolynomial.X i) ^ (c.get j / Nat.gcd (c.get i) (c.get j)) *
         (MvPolynomial.X j) ^ (c.get i / Nat.gcd (c.get i) (c.get j))) ^
      Nat.gcd (c.get i) (c.get j)

/-- Number of simple graphs fixed by a permutation of cycle lengths `c` whose
maximum degree is at most `D`, obtained by summing the coefficients of
`cyclePoly c` with every variable exponent at most `D`. -/
noncomputable def cycleFixedCount (D : ℕ) (c : List ℕ) : ℕ :=
  ∑ d : Fin c.length → Fin (D + 1),
    MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm fun i => (d i : ℕ)) (cyclePoly c)

/-- Explicit Pólya cycle-index formula for the number of unlabeled simple graphs
on `n` vertices of maximum degree at most `D`. -/
noncomputable def allGraphCountQ (D n : ℕ) : ℚ :=
  ∑ p : n.Partition,
    (cycleFixedCount D (p.parts.sort (· ≤ ·)) : ℚ) / (centralizerSize p : ℚ)

/-- Auxiliary logarithmic-derivative sequence $s_D(n)$ satisfying
$n g_{\le D}(n) = \sum_{k=1}^n s_D(k) g_{\le D}(n - k)$. -/
noncomputable def eulerAux (D : ℕ) : ℕ → ℚ
  | 0 => 0
  | n + 1 =>
    ((n + 1 : ℕ) : ℚ) * allGraphCountQ D (n + 1) -
      ∑ k : Fin n, eulerAux D (k.1 + 1) * allGraphCountQ D (n - k.1)

/-- Explicit Möbius-inverted Euler transform formula for the number of connected
unlabeled simple graphs on `n` vertices of maximum degree at most `D`. -/
noncomputable def connGraphCountLeQ (D n : ℕ) : ℚ :=
  if n = 0 then 0
  else (∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : ℚ) * eulerAux D d) / (n : ℚ)

/-- Explicit formula for the number of connected unlabeled simple graphs on `n`
vertices whose maximum degree is exactly `D`. -/
noncomputable def connGraphCountEqQ (D n : ℕ) : ℚ :=
  match D with
  | 0 => connGraphCountLeQ 0 n
  | D + 1 => connGraphCountLeQ (D + 1) n - connGraphCountLeQ D n

/-- Ordinary generating function $G_{\le D}(x) = \sum_{n \ge 0} g_{\le D}(n) x^n$
of all unlabeled simple graphs of maximum degree at most `D`. -/
noncomputable def allGraphSeries (D : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (allGraphCountQ D)

/-- Ordinary generating function $F_{\le D}(x) = \sum_{n \ge 1} c_{\le D}(n) x^n$
of connected unlabeled simple graphs of maximum degree at most `D`. -/
noncomputable def connGraphSeries (D : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (connGraphCountLeQ D)

/-- The Pólya–Euler log series $\sum_{k \ge 1} F_{\le D}(x^k) / k$, whose
$x^n$-coefficient for $n \ge 1$ is $\sum_{k \mid n} c_{\le D}(n / k) / k$. -/
noncomputable def polyaLogSeries (D : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    if n = 0 then 0
    else ∑ k ∈ n.divisors, PowerSeries.coeff (n / k) (connGraphSeries D) / (k : ℚ)

open Classical in
theorem main :
    (∀ n D : ℕ,
      (Nat.card {q : Unlabelled n // q.out.maxDegree ≤ D} : ℚ) = allGraphCountQ D n ∧
      (Nat.card {q : Unlabelled n // q.out.Connected ∧ q.out.maxDegree ≤ D} : ℚ) =
        connGraphCountLeQ D n ∧
      (Nat.card {q : Unlabelled n // q.out.Connected ∧ q.out.maxDegree = D} : ℚ) =
        connGraphCountEqQ D n) ∧
    (∀ D : ℕ,
      allGraphSeries D = (PowerSeries.exp ℚ).subst (polyaLogSeries D)) := by
  sorry

end OMA.S_mo_353308_c3
