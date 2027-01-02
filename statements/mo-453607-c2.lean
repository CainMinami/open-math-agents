-- corrects: mo-453607
import Mathlib

/-!
# Combinatorial formula for log discrepancies of toric exceptional divisors

Let $X = U_\sigma$ be an affine toric variety defined by a rational polyhedral cone
$\sigma \subset \mathbb{R}^d$ with primitive ray generators $\{v_\rho\}_{\rho \in \iota}$.
On the torus $T_N = \mathrm{Spec}\,\mathbb{Q}[x_1^{\pm 1}, \dots, x_d^{\pm 1}]$, a
nowhere-vanishing $r$-pluricanonical form is $\eta = g \cdot (dx_1 \wedge \cdots \wedge dx_d)^{\otimes r}$
where $g \in \mathbb{Q}[x_1^{\pm 1}, \dots, x_d^{\pm 1}]^\times$. Pulling $\eta$ back
to a smooth toric chart $U_W \cong \mathbb{A}^d$ determined by a unimodular matrix
$W \in \mathrm{GL}_d(\mathbb{Z})$ (whose columns are the primitive ray generators of a
smooth cone) via the monomial map $x_a = \prod_j y_j^{W_{a,j}}$ multiplies the pullback of
$g$ by the $r$-th power of the Jacobian determinant $\det(\partial x_a / \partial y_b)$.
The discrepancy along the $j$-th coordinate divisor $D_j = \{y_j = 0\}$ is
$\frac{1}{r}\mathrm{ord}_{y_j}(\pi_W^*(\eta))$ and the log discrepancy is
$A_X(D_j) = 1 + \frac{1}{r}\mathrm{ord}_{y_j}(\pi_W^*(\eta))$.

We formalize and prove:
1. For any $\mathbb{Q}$-Gorenstein affine toric variety $X = U_\sigma$ with a regular
   nowhere-vanishing $r$-pluricanonical form on $X_{\mathrm{reg}}$, there is a linear
   functional $m_\sigma \in \mathbb{Q}^d$ (unique when the rays span $\mathbb{Q}^d$)
   satisfying $\langle m_\sigma, v_\rho \rangle = 1$ on every ray generator of $\sigma$,
   such that $A_X(D_j) = \langle m_\sigma, w_j \rangle$ for every smooth toric chart $W$
   and column $w_j$ of $W$.
2. Conversely, any $m_\sigma \in \frac{1}{r}\mathbb{Z}^d$ with $\langle m_\sigma, v_\rho \rangle = 1$
   on every ray generator arises from a regular nowhere-vanishing $r$-pluricanonical form
   on $X_{\mathrm{reg}}$ with log discrepancies $A_X(D_j) = \langle m_\sigma, w_j \rangle$.
3. For the example cone $C = \mathrm{Cone}((0,1),(n,1)) \subset \mathbb{R}^2$ ($n \ge 1$)
   and its subdivision into smooth cones $C_i = \mathrm{Cone}((i-1,1),(i,1))$ ($1 \le i \le n$),
   each $C_i$ is unimodular and maps regular functions on $U_C$ to regular functions on
   $U_{C_i}$, $X = U_C$ is Gorenstein with unique $m_C = (0, 1)$, and every toric divisor
   $D_i$ in the resolution $Y \to X$ has log discrepancy $A_X(D_i) = 1$.

Source: https://mathoverflow.net/questions/453607
-/

namespace OMA.S_mo_453607_c2

/-- The torus coordinate ring $\mathbb{Q}[x_1^{\pm 1}, \dots, x_d^{\pm 1}]$. -/
abbrev LaurentPoly (d : ℕ) := AddMonoidAlgebra ℚ (Fin d → ℤ)

/-- The $a$-th torus coordinate $x_a \in \mathbb{Q}[x_1^{\pm 1}, \dots, x_d^{\pm 1}]$. -/
noncomputable def coord {d : ℕ} (a : Fin d) : LaurentPoly d :=
  AddMonoidAlgebra.single (Pi.single a 1) 1

/-- Formal partial derivative $\partial / \partial y_b$ on $\mathbb{Q}[y_1^{\pm 1}, \dots, y_d^{\pm 1}]$. -/
noncomputable def partialDeriv {d : ℕ} (b : Fin d) (f : LaurentPoly d) : LaurentPoly d :=
  f.coeff.sum fun e c => AddMonoidAlgebra.single (e - Pi.single b 1) (c * (e b : ℚ))

/-- Monomial pullback $\pi_W^* : \mathbb{Q}[x^{\pm 1}] \to \mathbb{Q}[y^{\pm 1}]$ for
    $x_a = \prod_j y_j^{W_{a,j}}$, where column $j$ of $W$ is the $j$-th ray generator. -/
noncomputable def pullback {d : ℕ} (W : Matrix (Fin d) (Fin d) ℤ) (f : LaurentPoly d) :
    LaurentPoly d :=
  AddMonoidAlgebra.mapDomain (W.transpose.mulVec) f

/-- The Jacobian matrix $(\partial (\pi_W^* x_a) / \partial y_b)_{a,b}$ of the monomial chart map. -/
noncomputable def jacobianMatrix {d : ℕ} (W : Matrix (Fin d) (Fin d) ℤ) :
    Matrix (Fin d) (Fin d) (LaurentPoly d) :=
  fun a b => partialDeriv b (pullback W (coord a))

/-- The coefficient of $(dy_1 \wedge \cdots \wedge dy_d)^{\otimes r}$ in the pullback
    $\pi_W^*(g \cdot (dx_1 \wedge \cdots \wedge dx_d)^{\otimes r})$. -/
noncomputable def pullbackFormCoeff {d : ℕ} (W : Matrix (Fin d) (Fin d) ℤ)
    (g : LaurentPoly d) (r : ℕ) : LaurentPoly d :=
  pullback W g * (jacobianMatrix W).det ^ r

/-- Algebraic order of vanishing $\mathrm{ord}_{y_j}(f)$ along the coordinate divisor
    $D_j = \{y_j = 0\}$ for a nonzero Laurent polynomial $f$. -/
noncomputable def ord {d : ℕ} (j : Fin d) (f : LaurentPoly d) : ℤ :=
  if h : f.coeff.support.Nonempty then
    (f.coeff.support.image (fun e => e j)).min' (h.image _)
  else
    0

/-- Discrepancy $a(D_j, X) = \frac{1}{r}\mathrm{ord}_{y_j}(\pi_W^*(\eta))$ of the $j$-th
    coordinate divisor of the smooth chart $U_W$ with respect to $\eta = (g, r)$. -/
noncomputable def discrepancy {d : ℕ} (W : Matrix (Fin d) (Fin d) ℤ) (j : Fin d)
    (g : LaurentPoly d) (r : ℕ) : ℚ :=
  (ord j (pullbackFormCoeff W g r) : ℚ) / (r : ℚ)

/-- Log discrepancy $A_X(D_j) = 1 + a(D_j, X)$. -/
noncomputable def logDiscrepancy {d : ℕ} (W : Matrix (Fin d) (Fin d) ℤ) (j : Fin d)
    (g : LaurentPoly d) (r : ℕ) : ℚ :=
  1 + discrepancy W j g r

/-- A nowhere-vanishing $r$-pluricanonical form $\eta = (g, r)$ on the torus extends to a
    regular nowhere-vanishing section of $\mathcal{O}_X(r K_X)$ on the smooth locus of
    $X = U_\sigma$ (with ray generators `v`) if its order of vanishing along every
    boundary prime divisor $D_\rho$ is zero. -/
def IsRegPluricanonical {d : ℕ} {ι : Type} (v : ι → Fin d → ℤ)
    (g : LaurentPoly d) (r : ℕ) : Prop :=
  0 < r ∧ IsUnit g ∧
    ∀ ρ : ι, ∃ (W : Matrix (Fin d) (Fin d) ℤ) (j₀ : Fin d),
      IsUnit W.det ∧ (∀ a, W a j₀ = v ρ a) ∧
      ord j₀ (pullbackFormCoeff W g r) = 0

/-- The two ray generators $(0,1)$ and $(n,1)$ of the example cone $C \subseteq \mathbb{R}^2$. -/
def exampleRays (n : ℕ) : Fin 2 → Fin 2 → ℤ
  | 0 => ![0, 1]
  | 1 => ![(n : ℤ), 1]

/-- The $i$-th unimodular cone matrix $C_i = \mathrm{Cone}((i-1,1), (i,1))$ in the resolution. -/
def exampleConeMatrix (i : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(i : ℤ) - 1, (i : ℤ); 1, 1]

theorem main :
    (∀ (d : ℕ) (ι : Type) (v : ι → Fin d → ℤ) (g : LaurentPoly d) (r : ℕ),
      IsRegPluricanonical v g r →
      ∃ m : Fin d → ℚ,
        (∀ ρ : ι, ∑ a : Fin d, m a * (v ρ a : ℚ) = 1) ∧
        (∀ (W : Matrix (Fin d) (Fin d) ℤ) (j : Fin d), IsUnit W.det →
          logDiscrepancy W j g r = ∑ a : Fin d, m a * (W a j : ℚ)) ∧
        ((∀ w : Fin d → ℚ, (∀ ρ : ι, ∑ a : Fin d, w a * (v ρ a : ℚ) = 0) → w = 0) →
          ∀ m' : Fin d → ℚ, (∀ ρ : ι, ∑ a : Fin d, m' a * (v ρ a : ℚ) = 1) → m' = m)) ∧
    (∀ (d : ℕ) (ι : Type) (v : ι → Fin d → ℤ) (m : Fin d → ℚ) (r : ℕ),
      0 < r →
      (∀ a : Fin d, ∃ z : ℤ, (r : ℚ) * m a = (z : ℚ)) →
      (∀ ρ : ι, ∑ a : Fin d, m a * (v ρ a : ℚ) = 1) →
      ∃ g : LaurentPoly d,
        IsUnit g ∧
        (∀ (ρ : ι) (W : Matrix (Fin d) (Fin d) ℤ) (j₀ : Fin d),
          IsUnit W.det → (∀ a, W a j₀ = v ρ a) →
          ord j₀ (pullbackFormCoeff W g r) = 0) ∧
        (∀ (W : Matrix (Fin d) (Fin d) ℤ) (j : Fin d), IsUnit W.det →
          logDiscrepancy W j g r = ∑ a : Fin d, m a * (W a j : ℚ))) ∧
    (∀ n : ℕ, 0 < n →
      (∀ i : ℕ, 1 ≤ i → i ≤ n →
        IsUnit (exampleConeMatrix i).det ∧
        ∀ m : Fin 2 → ℤ,
          (∀ ρ : Fin 2, 0 ≤ ∑ a : Fin 2, m a * exampleRays n ρ a) →
          ∀ j : Fin 2, 0 ≤ (exampleConeMatrix i).transpose.mulVec m j) ∧
      (∃ g₀ : LaurentPoly 2, IsRegPluricanonical (exampleRays n) g₀ 1) ∧
      (∀ m : Fin 2 → ℚ,
        (∀ ρ : Fin 2, ∑ a : Fin 2, m a * (exampleRays n ρ a : ℚ) = 1) ↔
        m = ![0, 1]) ∧
      (∀ (g : LaurentPoly 2) (r : ℕ),
        IsRegPluricanonical (exampleRays n) g r →
        ∀ i : ℕ, 1 ≤ i → i ≤ n →
          logDiscrepancy (exampleConeMatrix i) 0 g r = 1 ∧
          logDiscrepancy (exampleConeMatrix i) 1 g r = 1)) := by
  sorry

end OMA.S_mo_453607_c2
