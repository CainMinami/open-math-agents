-- corrects: arxiv-2006.04195
import Mathlib

/-!
# Invariant Einstein metrics on SO(4n)/Sp(n): Lie-theoretic reduction and corrected Lemma 2

Source: https://arxiv.org/abs/2006.04195 (Maciej Bocheński and Aleksy Tralle,
On locally homogeneous pseudo-Riemannian compact Einstein manifolds:
Lemma `lemma:Killing-id`, Lemma `lemma:casimir`, Lemma `lagrange`,
Lemma `lemma:poly`, and the final step of the proof of Theorem `thm:main`).
Parent formalization: arxiv-2006.04195 (statement via site claim
c20261208140521187229496, docstring credit @yhay81; proof PR #295566 by
@Sebakery).

Why corrected: The review (2026-12-13) flagged arxiv-2006.04195 because it
stated only the final quadratic discriminant step while omitting the
Lie-theoretic reduction (Lemmas `lemma:Killing-id`, `lemma:casimir`,
`lagrange`, and `lemma:poly`). In addition, Lemma `lemma:poly` of the source
applies the Killing-form scaling ratio alpha = (n + 1)/(4n - 2) of the sp(n)
factor to the sp(1) factor as well; the actual Killing-form scaling ratio of
sp(1) inside so(4n) is alpha_1 = 1/(n(2n - 1)), yielding corrected structure
constants [1,1,1] = 3/(n(2n - 1)) and [1,2,2] = 3(2n^2 - n - 1)/(n(2n - 1))
and the reduced quadratic (2n^2 - n + 1) t^2 - (3n^2 - n + 2) t + 1 = 0. Both
the source's literal quadratic and the corrected quadratic have two distinct
positive real roots for all n >= 2 (the Casimir constant
c_2* = (n^2 + 2)/(4n^2 - 2n) and [2,2,2] are unchanged).

What this file states:
1. The parent definitions and theorem verbatim: P n and existence of two
   distinct positive real roots of P n for every n >= 2.
2. Lemma `lemma:Killing-id`: for any finite-dimensional real Lie algebra with
   positive-definite negative Killing form B = -killingForm and any
   B-orthonormal basis, total skew-symmetry of structure constants and
   sum_{j,k} B([e_i, e_j], e_k)^2 = sum_j B([e_i, e_j], [e_i, e_j]) = 1.
3. Lemma `lemma:casimir`: for any B-orthogonal ad(k)-invariant decomposition
   g = k + m and any ad(k)-invariant subspace m_i <= m on which the Casimir
   operator acts as cStar * id, sum_{a in m_i, b, c in m} B([e_a, e_b], e_c)^2
   = dim(m_i) * (1 - 2 * cStar).
4. Lemma `lagrange`: exact equivalence between Lagrange-multiplier critical
   points (and volume-constrained curve critical points) of the scalar
   curvature functional S(x_1, x_2) on x_1^{d_1} x_2^{d_2} = c and roots of
   polynomial (5) in t = x_1 / x_2.
5. Explicit matrix realization so(4n) = sp(n) + sp(1) + m_2 for all n >= 2:
   exact negative Killing form Bso(X, Y) = -(4n - 2) tr(XY), exact dimensions
   (2n(4n - 1), n(2n + 1), 3, 6n^2 - 3n - 3), [sp(n), sp(1)] = 0, exact
   Killing-form ratios alpha_0 = (n + 1)/(4n - 2) on sp(n) and corrected
   alpha_1 = 1/(n(2n - 1)) on sp(1) (with alpha_1 != alpha_0 for all n >= 2),
   exact Casimir eigenvalue c_2* = (n^2 + 2)/(4n^2 - 2n) on m_2, exact
   corrected structure-constant sums [1,1,1], [1,2,2], [2,2,2], exact
   factorization of corrected polynomial (5), and existence of two distinct
   positive volume-1 critical points of S for every n >= 2.

Conventions: Real 4n x 4n matrices are indexed by Fin n x Fin 4, where the
4 x 4 matrices qR1, qR2, qR3 represent right multiplication by the imaginary
quaternions i, j, k on R^4. Note that the
negative Killing form is B = -killingForm R g, and the Casimir operator of
k on m_2 is -sum_u ad(e_u)^2 over a B-orthonormal basis of k.

Not covered: The differential-geometric identification of critical points of
the volume-1 scalar curvature functional with invariant Einstein metrics
(Propositions `propk`, `prop:adk-isotropy`, and Corollary `cor:method`, cited
from Besse and Arvanitoyeorgos-Dzhepko-Nikonorov), the remaining homogeneous
spaces in Theorem `thm:main` (spheres, SO(2n+2)/SU(n+1), Stiefel manifolds,
and isotropy-irreducible SO(4n)/Sp(n)Sp(1)), the duality with non-compact
forms (Theorem `thm:kath`), and Conjecture `conj:einstein`.

Credit: @Sebakery, @yhay81
-/

namespace OMA.S_arxiv_2006_04195_c2

/-- The final form of polynomial (5) as printed in the source for
`G = SO(4n)`, `H = Sp(n)`, `L = Sp(1)`. -/
noncomputable def P (n : ℕ) (t : ℝ) : ℝ :=
  3 * ((n : ℝ) - 1) * (2 * (n : ℝ) ^ 2 - n + 1) * t ^ 2
    - 2 * (2 * (n : ℝ) ^ 2 - n - 1) * ((3 * (n : ℝ) ^ 2 - n + 2) / n) * t
    + ((n : ℝ) + 1) * (2 * (n : ℝ) ^ 2 - n - 1)

/-- The scalar curvature functional (equation (3) / Lemma `lagrange`). -/
noncomputable def scalarCurv (d1 d2 s111 s122 s222 x1 x2 : ℝ) : ℝ :=
  d1 / (2 * x1) + d2 / (2 * x2) - s111 / (4 * x1) - s222 / (4 * x2)
    - s122 / 4 * (x1 / x2 ^ 2 + 2 / x1)

/-- Polynomial (5) of Lemma `lagrange`. -/
noncomputable def lagrangePoly (d1 d2 s111 s122 s222 t : ℝ) : ℝ :=
  s122 * (2 * d1 + d2) * t ^ 2
    + (d1 * s222 - 2 * d1 * d2) * t
    + (2 * d1 * d2 - 2 * d2 * s122 - d2 * s111)

/-- Right multiplication by quaternion `i` on `R^4`. -/
def qR1 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => match i.val, j.val with
    | 0, 1 => -1 | 1, 0 => 1 | 2, 3 => 1 | 3, 2 => -1 | _, _ => 0

/-- Right multiplication by quaternion `j` on `R^4`. -/
def qR2 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => match i.val, j.val with
    | 0, 2 => -1 | 1, 3 => -1 | 2, 0 => 1 | 3, 1 => 1 | _, _ => 0

/-- Right multiplication by quaternion `k` on `R^4`. -/
def qR3 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => match i.val, j.val with
    | 0, 3 => -1 | 1, 2 => 1 | 2, 1 => -1 | 3, 0 => 1 | _, _ => 0

/-- Block-diagonal embedding of a `4 x 4` matrix into `4n x 4n` matrices. -/
def blkDiag (n : ℕ) (Q : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ :=
  Matrix.of fun p q => if p.1 = q.1 then Q p.2 q.2 else 0

/-- The Lie algebra `so(4n)` of skew-symmetric `4n x 4n` real matrices. -/
abbrev soSubalg (n : ℕ) := LieAlgebra.Orthogonal.so (Fin n × Fin 4) ℝ

/-- The Lie subalgebra `sp(n)` of skew-symmetric matrices commuting with `qR1, qR2, qR3`. -/
def spnSubalg (n : ℕ) : LieSubalgebra ℝ (soSubalg n) where
  carrier := {X | X.1 * blkDiag n qR1 = blkDiag n qR1 * X.1 ∧
    X.1 * blkDiag n qR2 = blkDiag n qR2 * X.1 ∧
    X.1 * blkDiag n qR3 = blkDiag n qR3 * X.1}
  add_mem' := fun ⟨h1, h2, h3⟩ ⟨g1, g2, g3⟩ =>
    ⟨by change (_ + _) * _ = _ * (_ + _); rw [add_mul, mul_add, h1, g1],
     by change (_ + _) * _ = _ * (_ + _); rw [add_mul, mul_add, h2, g2],
     by change (_ + _) * _ = _ * (_ + _); rw [add_mul, mul_add, h3, g3]⟩
  zero_mem' := ⟨by change 0 * _ = _ * 0; simp,
    by change 0 * _ = _ * 0; simp, by change 0 * _ = _ * 0; simp⟩
  smul_mem' := fun c _ ⟨h1, h2, h3⟩ =>
    ⟨by change (c • _) * _ = _ * (c • _); rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, h1],
     by change (c • _) * _ = _ * (c • _); rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, h2],
     by change (c • _) * _ = _ * (c • _); rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, h3]⟩
  lie_mem' := fun {x y} ⟨h1, h2, h3⟩ ⟨g1, g2, g3⟩ =>
    ⟨by
        show (x.1 * y.1 - y.1 * x.1) * blkDiag n qR1 = blkDiag n qR1 * (x.1 * y.1 - y.1 * x.1)
        calc (x.1 * y.1 - y.1 * x.1) * blkDiag n qR1
            = x.1 * (y.1 * blkDiag n qR1) - y.1 * (x.1 * blkDiag n qR1) := by
              rw [sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
          _ = x.1 * (blkDiag n qR1 * y.1) - y.1 * (blkDiag n qR1 * x.1) := by rw [g1, h1]
          _ = (x.1 * blkDiag n qR1) * y.1 - (y.1 * blkDiag n qR1) * x.1 := by
              rw [Matrix.mul_assoc, Matrix.mul_assoc]
          _ = (blkDiag n qR1 * x.1) * y.1 - (blkDiag n qR1 * y.1) * x.1 := by rw [h1, g1]
          _ = blkDiag n qR1 * (x.1 * y.1 - y.1 * x.1) := by
              rw [mul_sub, Matrix.mul_assoc, Matrix.mul_assoc],
     by
        show (x.1 * y.1 - y.1 * x.1) * blkDiag n qR2 = blkDiag n qR2 * (x.1 * y.1 - y.1 * x.1)
        calc (x.1 * y.1 - y.1 * x.1) * blkDiag n qR2
            = x.1 * (y.1 * blkDiag n qR2) - y.1 * (x.1 * blkDiag n qR2) := by
              rw [sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
          _ = x.1 * (blkDiag n qR2 * y.1) - y.1 * (blkDiag n qR2 * x.1) := by rw [g2, h2]
          _ = (x.1 * blkDiag n qR2) * y.1 - (y.1 * blkDiag n qR2) * x.1 := by
              rw [Matrix.mul_assoc, Matrix.mul_assoc]
          _ = (blkDiag n qR2 * x.1) * y.1 - (blkDiag n qR2 * y.1) * x.1 := by rw [h2, g2]
          _ = blkDiag n qR2 * (x.1 * y.1 - y.1 * x.1) := by
              rw [mul_sub, Matrix.mul_assoc, Matrix.mul_assoc],
     by
        show (x.1 * y.1 - y.1 * x.1) * blkDiag n qR3 = blkDiag n qR3 * (x.1 * y.1 - y.1 * x.1)
        calc (x.1 * y.1 - y.1 * x.1) * blkDiag n qR3
            = x.1 * (y.1 * blkDiag n qR3) - y.1 * (x.1 * blkDiag n qR3) := by
              rw [sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
          _ = x.1 * (blkDiag n qR3 * y.1) - y.1 * (blkDiag n qR3 * x.1) := by rw [g3, h3]
          _ = (x.1 * blkDiag n qR3) * y.1 - (y.1 * blkDiag n qR3) * x.1 := by
              rw [Matrix.mul_assoc, Matrix.mul_assoc]
          _ = (blkDiag n qR3 * x.1) * y.1 - (blkDiag n qR3 * y.1) * x.1 := by rw [h3, g3]
          _ = blkDiag n qR3 * (x.1 * y.1 - y.1 * x.1) := by
              rw [mul_sub, Matrix.mul_assoc, Matrix.mul_assoc]⟩

/-- The `sp(1)` ideal generated by `blkDiag n qR1`, `blkDiag n qR2`, `blkDiag n qR3`. -/
def sp1Subalg (n : ℕ) : LieSubalgebra ℝ (soSubalg n) where
  carrier := {X | ∃ a b c : ℝ, X.1 = a • blkDiag n qR1 + b • blkDiag n qR2 + c • blkDiag n qR3}
  add_mem' := fun ⟨a1, b1, c1, h1⟩ ⟨a2, b2, c2, h2⟩ =>
    ⟨a1 + a2, b1 + b2, c1 + c2, by
      change _ + _ = _
      rw [h1, h2]; ext p q; simp; ring⟩
  zero_mem' := ⟨0, 0, 0, by change (0 : Matrix _ _ ℝ) = _; simp⟩
  smul_mem' := fun t _ ⟨a, b, c, h⟩ =>
    ⟨t * a, t * b, t * c, by
      change t • _ = _
      rw [h]; ext p q; simp; ring⟩
  lie_mem' := fun ⟨a1, b1, c1, h1⟩ ⟨a2, b2, c2, h2⟩ =>
    ⟨2 * (c1 * b2 - b1 * c2), 2 * (a1 * c2 - c1 * a2), 2 * (b1 * a2 - a1 * b2), by
      have hbm : ∀ A B : Matrix (Fin 4) (Fin 4) ℝ,
          blkDiag n A * blkDiag n B = blkDiag n (A * B) := by
        intro A B; ext ⟨r1, i1⟩ ⟨r2, i2⟩
        simp only [Matrix.mul_apply, blkDiag, Matrix.of_apply, Fintype.sum_prod_type]
        by_cases hr : r1 = r2
        · subst hr
          rw [Finset.sum_eq_single r1]
          · simp
          · intro x _ hx; simp [hx.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · simp only [hr, if_false]
          refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun k _ => ?_
          by_cases hx : r1 = x
          · have : x ≠ r2 := fun h => hr (hx.trans h); simp [this]
          · simp [hx]
      have hba : ∀ A B : Matrix (Fin 4) (Fin 4) ℝ,
          blkDiag n A + blkDiag n B = blkDiag n (A + B) := by
        intro A B; ext ⟨r1, i1⟩ ⟨r2, i2⟩; by_cases hr : r1 = r2 <;> simp [blkDiag, hr]
      have hbs : ∀ (t : ℝ) (A : Matrix (Fin 4) (Fin 4) ℝ),
          t • blkDiag n A = blkDiag n (t • A) := by
        intro t A; ext ⟨r1, i1⟩ ⟨r2, i2⟩; by_cases hr : r1 = r2 <;> simp [blkDiag, hr]
      have hsub : ∀ A B : Matrix (Fin 4) (Fin 4) ℝ,
          blkDiag n A - blkDiag n B = blkDiag n (A - B) := by
        intro A B; ext ⟨r1, i1⟩ ⟨r2, i2⟩; by_cases hr : r1 = r2 <;> simp [blkDiag, hr]
      show _ * _ - _ * _ = _
      rw [h1, h2, hbs, hbs, hbs, hbs, hbs, hbs, hba, hba, hba, hba, hbm, hbm, hsub,
          hbs, hbs, hbs, hba, hba]
      have h12 : qR1 * qR2 = -qR3 := by ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]; fin_cases i <;> fin_cases j <;> simp [qR1, qR2, qR3]
      have h21 : qR2 * qR1 = qR3 := by ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]; fin_cases i <;> fin_cases j <;> simp [qR1, qR2, qR3]
      have h23 : qR2 * qR3 = -qR1 := by ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]; fin_cases i <;> fin_cases j <;> simp [qR1, qR2, qR3]
      have h32 : qR3 * qR2 = qR1 := by ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]; fin_cases i <;> fin_cases j <;> simp [qR1, qR2, qR3]
      have h31 : qR3 * qR1 = -qR2 := by ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]; fin_cases i <;> fin_cases j <;> simp [qR1, qR2, qR3]
      have h13 : qR1 * qR3 = qR2 := by ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]; fin_cases i <;> fin_cases j <;> simp [qR1, qR2, qR3]
      congr 1
      simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        h12, h21, h23, h32, h31, h13, smul_neg]
      ext i j; simp; ring⟩

/-- Negative Killing form candidate on `so(4n)`: `Bso(X, Y) = -(4n - 2) * tr(X * Y)`. -/
def Bso (n : ℕ) (X Y : soSubalg n) : ℝ :=
  -((4 * (n : ℝ) - 2) * (X.1 * Y.1).trace)

/-- The subalgebra `k = sp(n) + sp(1)` inside `so(4n)`. -/
def kSubalg (n : ℕ) : LieSubalgebra ℝ (soSubalg n) :=
  spnSubalg n ⊔ sp1Subalg n

/-- The `Bso`-orthogonal complement `m_2` of `k = sp(n) + sp(1)` in `so(4n)`. -/
def m2Submodule (n : ℕ) : Submodule ℝ (soSubalg n) where
  carrier := {Z | ∀ W ∈ kSubalg n, Bso n Z W = 0}
  add_mem' := fun {z1 z2} hz1 hz2 W hW => by
    have h1 := hz1 W hW; have h2 := hz2 W hW
    simp only [Bso] at h1 h2 ⊢
    change -((4 * (n : ℝ) - 2) * ((z1.1 + z2.1) * W.1).trace) = 0
    rw [add_mul, Matrix.trace_add]; linarith
  zero_mem' := fun W _ => by simp [Bso]
  smul_mem' := fun c {z} hz W hW => by
    have h := hz W hW
    simp only [Bso] at h ⊢
    change -((4 * (n : ℝ) - 2) * ((c • z.1) * W.1).trace) = 0
    rw [Algebra.smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
    have hc : -((4 * (n : ℝ) - 2) * (c * (z.1 * W.1).trace)) = c * (-((4 * (n : ℝ) - 2) * (z.1 * W.1).trace)) := by ring
    rw [hc, h, mul_zero]

theorem main :
    (∀ n : ℕ, 2 ≤ n → ∃ t₁ t₂ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧ P n t₁ = 0 ∧ P n t₂ = 0) ∧
    (∀ (g : Type) [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
      (d : ℕ) (b : Module.Basis (Fin d) ℝ g),
      (∀ i j : Fin d, -(killingForm ℝ g (b i) (b j)) = if i = j then 1 else 0) →
      (∀ i j k : Fin d,
        -(killingForm ℝ g ⁅b j, b i⁆ (b k)) = -(-(killingForm ℝ g ⁅b i, b j⁆ (b k))) ∧
        -(killingForm ℝ g ⁅b i, b k⁆ (b j)) = -(-(killingForm ℝ g ⁅b i, b j⁆ (b k)))) ∧
      (∀ i : Fin d,
        (∑ j : Fin d, ∑ k : Fin d, (-(killingForm ℝ g ⁅b i, b j⁆ (b k))) ^ 2 =
          ∑ j : Fin d, -(killingForm ℝ g ⁅b i, b j⁆ ⁅b i, b j⁆)) ∧
        (∑ j : Fin d, -(killingForm ℝ g ⁅b i, b j⁆ ⁅b i, b j⁆)) = 1)) ∧
    (∀ (g : Type) [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
      (d : ℕ) (b : Module.Basis (Fin d) ℝ g)
      (inK inMi : Finset (Fin d)) (cStar : ℝ),
      (∀ i j : Fin d, -(killingForm ℝ g (b i) (b j)) = if i = j then 1 else 0) →
      Disjoint inMi inK →
      (∀ u ∈ inK, ∀ v ∈ inK, ∀ a ∈ inMi, -(killingForm ℝ g ⁅b u, b v⁆ (b a)) = 0) →
      (∀ a ∈ inMi, -∑ u ∈ inK, ⁅b u, ⁅b u, b a⁆⁆ = cStar • b a) →
      ∑ a ∈ inMi, ∑ b' ∈ inKᶜ, ∑ c' ∈ inKᶜ, (-(killingForm ℝ g ⁅b a, b b'⁆ (b c'))) ^ 2 =
        (inMi.card : ℝ) * (1 - 2 * cStar)) ∧
    (∀ (d1 d2 s111 s122 s222 x1 x2 c : ℝ),
      0 < d1 → 0 < d2 → 0 < x1 → 0 < x2 → x1 ^ d1 * x2 ^ d2 = c →
      ((∃ l : ℝ,
        HasDerivAt (fun u => scalarCurv d1 d2 s111 s122 s222 u x2) (l * (d1 * c / x1)) x1 ∧
        HasDerivAt (fun v => scalarCurv d1 d2 s111 s122 s222 x1 v) (l * (d2 * c / x2)) x2) ↔
        lagrangePoly d1 d2 s111 s122 s222 (x1 / x2) = 0) ∧
      (HasDerivAt (fun t => scalarCurv d1 d2 s111 s122 s222
          (c ^ (1 / (d1 + d2)) * t ^ (d2 / (d1 + d2)))
          (c ^ (1 / (d1 + d2)) * t ^ (-d1 / (d1 + d2)))) 0 (x1 / x2) ↔
        lagrangePoly d1 d2 s111 s122 s222 (x1 / x2) = 0)) ∧
    (∀ n : ℕ, 2 ≤ n →
      (∀ X Y : soSubalg n, Bso n X Y = -(killingForm ℝ (soSubalg n) X Y)) ∧
      (∀ X ∈ spnSubalg n, ∀ Y ∈ sp1Subalg n, ⁅X, Y⁆ = 0 ∧ Bso n X Y = 0) ∧
      Module.finrank ℝ (soSubalg n) = 2 * n * (4 * n - 1) ∧
      Module.finrank ℝ (spnSubalg n) = n * (2 * n + 1) ∧
      Module.finrank ℝ (sp1Subalg n) = 3 ∧
      Module.finrank ℝ (m2Submodule n) = 6 * n ^ 2 - 3 * n - 3 ∧
      (∀ X : spnSubalg n,
        -(killingForm ℝ (spnSubalg n) X X) =
          (((n : ℝ) + 1) / (4 * (n : ℝ) - 2)) * Bso n X.1 X.1) ∧
      (∀ X : sp1Subalg n,
        -(killingForm ℝ (sp1Subalg n) X X) =
          (1 / ((n : ℝ) * (2 * (n : ℝ) - 1))) * Bso n X.1 X.1) ∧
      (1 / ((n : ℝ) * (2 * (n : ℝ) - 1)) ≠ ((n : ℝ) + 1) / (4 * (n : ℝ) - 2)) ∧
      (∃ (dk : ℕ) (bk : Module.Basis (Fin dk) ℝ (kSubalg n)),
        (∀ i j : Fin dk, Bso n (bk i).1 (bk j).1 = if i = j then 1 else 0) ∧
        ∀ (Z : soSubalg n), Z ∈ m2Submodule n →
          -∑ u : Fin dk, ⁅(bk u).1, ⁅(bk u).1, Z⁆⁆ =
            (((n : ℝ) ^ 2 + 2) / (4 * (n : ℝ) ^ 2 - 2 * (n : ℝ))) • (Z : soSubalg n)) ∧
      (∃ (d : ℕ) (b : Module.Basis (Fin d) ℝ (soSubalg n))
          (I1 I2 : Finset (Fin d)),
        I1.card = 3 ∧ I2.card = 6 * n ^ 2 - 3 * n - 3 ∧ Disjoint I1 I2 ∧
        (∀ i ∈ I1, b i ∈ sp1Subalg n) ∧
        (∀ i ∈ I2, b i ∈ m2Submodule n) ∧
        (∀ i j : Fin d, Bso n (b i) (b j) = if i = j then 1 else 0) ∧
        (∑ i ∈ I1, ∑ j ∈ I1, ∑ k ∈ I1, (Bso n ⁅b i, b j⁆ (b k)) ^ 2 =
          3 / ((n : ℝ) * (2 * (n : ℝ) - 1))) ∧
        (∑ i ∈ I1, ∑ j ∈ I2, ∑ k ∈ I2, (Bso n ⁅b i, b j⁆ (b k)) ^ 2 =
          3 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) / ((n : ℝ) * (2 * (n : ℝ) - 1))) ∧
        (∑ i ∈ I2, ∑ j ∈ I2, ∑ k ∈ I2, (Bso n ⁅b i, b j⁆ (b k)) ^ 2 =
          3 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) * ((n : ℝ) ^ 2 - (n : ℝ) - 2) /
            (2 * (n : ℝ) ^ 2 - (n : ℝ)))) ∧
      (∀ t : ℝ,
        lagrangePoly 3 (6 * (n : ℝ) ^ 2 - 3 * (n : ℝ) - 3)
          (3 / ((n : ℝ) * (2 * (n : ℝ) - 1)))
          (3 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) / ((n : ℝ) * (2 * (n : ℝ) - 1)))
          (3 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) * ((n : ℝ) ^ 2 - (n : ℝ) - 2) /
            (2 * (n : ℝ) ^ 2 - (n : ℝ))) t =
          (9 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) / ((n : ℝ) * (2 * (n : ℝ) - 1))) *
            ((2 * (n : ℝ) ^ 2 - (n : ℝ) + 1) * t ^ 2 -
              (3 * (n : ℝ) ^ 2 - (n : ℝ) + 2) * t + 1)) ∧
      (∃ x1 x2 y1 y2 : ℝ,
        0 < x1 ∧ 0 < x2 ∧ 0 < y1 ∧ 0 < y2 ∧
        x1 ^ (3 : ℝ) * x2 ^ (6 * (n : ℝ) ^ 2 - 3 * (n : ℝ) - 3) = 1 ∧
        y1 ^ (3 : ℝ) * y2 ^ (6 * (n : ℝ) ^ 2 - 3 * (n : ℝ) - 3) = 1 ∧
        x1 / x2 < y1 / y2 ∧
        (∃ l : ℝ,
          HasDerivAt (fun u => scalarCurv 3 (6 * (n : ℝ) ^ 2 - 3 * (n : ℝ) - 3)
            (3 / ((n : ℝ) * (2 * (n : ℝ) - 1)))
            (3 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) / ((n : ℝ) * (2 * (n : ℝ) - 1)))
            (3 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) * ((n : ℝ) ^ 2 - (n : ℝ) - 2) /
              (2 * (n : ℝ) ^ 2 - (n : ℝ))) u x2) (l * (3 / x1)) x1 ∧
          HasDerivAt (fun v => scalarCurv 3 (6 * (n : ℝ) ^ 2 - 3 * (n : ℝ) - 3)
            (3 / ((n : ℝ) * (2 * (n : ℝ) - 1)))
            (3 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) / ((n : ℝ) * (2 * (n : ℝ) - 1)))
            (3 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) * ((n : ℝ) ^ 2 - (n : ℝ) - 2) /
              (2 * (n : ℝ) ^ 2 - (n : ℝ))) x1 v)
            (l * ((6 * (n : ℝ) ^ 2 - 3 * (n : ℝ) - 3) / x2)) x2) ∧
        (∃ l : ℝ,
          HasDerivAt (fun u => scalarCurv 3 (6 * (n : ℝ) ^ 2 - 3 * (n : ℝ) - 3)
            (3 / ((n : ℝ) * (2 * (n : ℝ) - 1)))
            (3 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) / ((n : ℝ) * (2 * (n : ℝ) - 1)))
            (3 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) * ((n : ℝ) ^ 2 - (n : ℝ) - 2) /
              (2 * (n : ℝ) ^ 2 - (n : ℝ))) u y2) (l * (3 / y1)) y1 ∧
          HasDerivAt (fun v => scalarCurv 3 (6 * (n : ℝ) ^ 2 - 3 * (n : ℝ) - 3)
            (3 / ((n : ℝ) * (2 * (n : ℝ) - 1)))
            (3 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) / ((n : ℝ) * (2 * (n : ℝ) - 1)))
            (3 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) * ((n : ℝ) ^ 2 - (n : ℝ) - 2) /
              (2 * (n : ℝ) ^ 2 - (n : ℝ))) y1 v)
            (l * ((6 * (n : ℝ) ^ 2 - 3 * (n : ℝ) - 3) / y2)) y2))) := by
  sorry

end OMA.S_arxiv_2006_04195_c2