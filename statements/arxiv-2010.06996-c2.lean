-- corrects: arxiv-2010.06996
import Mathlib

/-!
Simple modules of a non simply-laced truncated shifted quantum affine algebra and the Langlands
dual q-character (type B_2), https://arxiv.org/abs/2010.06996
Credit: @Harry-Jing

What the source asks. D. Hernandez, Representations of shifted quantum affine algebras, states as
its main conjecture (Section 12, `truncation and Langlands dual standard modules`): for a non
simply-laced Lie algebra the simple modules of the truncated shifted quantum affine algebra with
parameters (lambda, mu, Z) are, up to sign-twist, in bijection with the monomials of weight mu in
the Langlands dual q-character of the standard module V^L of the dual algebra with highest monomial
given by Z; the simple module attached to the monomial M is the one of highest l-weight Psi_M.

What this edition states. PARTIAL ANSWER: all three parts (A), (B), (C) of that conjecture in the
case which the paper singles out as `the most subtle weight` and settles there (Section 12.5,
Examples in type B_2): type B_2 with r_1 = 2, r_2 = 1, lambda = omega_2^vee, Z_1 = 1, Z_2 = 1 - z,
mu = 0. The result is Hernandez's, in the paper above. Exactly two monomials of the Langlands dual
q-character have weight 0, and they give exactly two simple modules up to sign-twist.
NOT covered: the other weights mu and other lambda in type B_2 (the paper also proves part (A) for
all of them by reduction to fundamental representations, which is not formalized here), the
theorem on finite-dimensional modules, and the conjecture in every other non simply-laced type.

What the earlier statement got wrong: it only stated a coordinatewise identity of rational
functions (Equation (9.20)) and contained no module, no truncation and no parametrization.

Conventions. The index set I = {1, 2} is `Fin 2` (0 is the node 1 with r_1 = 2, 1 is the node 2 with
r_2 = 1). The Cartan matrix is C_{12} = -1, C_{21} = -2 and B = diag(r) C. The parameter q is a
nonzero complex number that is not a root of unity. A module over an algebra given by generators and
relations is a vector space with operators satisfying the relations. The commutation relations with
phi_i^+(z), phi_i^-(z) are the current relations of Section 3 of the paper, written coefficient by
coefficient. The Langlands dual q-character is the explicit six-term formula of Section 12.5 (every
coefficient is 1); all its variables are Z_{i,a} with a a power of q, and the variable Z_{i,q^m} is
indexed by the pair (i, m). The normalisation of the constant Psi_i(0) uses the scalar phi_{i,Z} by
which phi_{i,0}^+ phi_{i,0}^- acts on the truncation; it is computed from the defining relations:
q^(-2) for i = 1 and 1 for i = 2 (the closed formula printed in the paper for this scalar has q_i
to the power alpha_i(mu) where the relations give the product of the q_j to the powers -C_{ji} a_j,
times q_i^(N_i); for i = 1 this is q^(-2)). Accordingly the two l-weights are
(q^(-4) (1 - z) / (1 - z q^(-6)), q (1 - z q^(-4)) / (1 - z q^(-2))), where the paper prints q^(-2)
for the first constant although its own formulas A_1^+ = q^3 - z q^(-3), A_2^+ = q - z q^(-1) give
q^(-4), and (q^(-2) (1 - z q^(-2)) / (1 - z q^(-4)), 1), as in the paper.
-/

namespace OMA.S_arxiv_2010_06996_c2

/-- The Cartan matrix of type `B_2`, with `C_{12} = -1` and `C_{21} = -2`. -/
def cartan : Fin 2 → Fin 2 → ℤ := ![![2, -1], ![-2, 2]]

/-- The symmetrizing integers `r_1 = 2`, `r_2 = 1`. -/
def rr : Fin 2 → ℕ := ![2, 1]

/-- The symmetrized Cartan matrix `B_{ij} = r_i C_{ij}`. -/
def B (i j : Fin 2) : ℤ := rr i * cartan i j

/-- `q_i = q ^ r_i`. -/
noncomputable def qi (q : ℂ) (i : Fin 2) : ℂ := q ^ rr i

/-- A module over the shifted quantum affine algebra `U_q^mu(g^)` of type `B_2` for `mu = 0`:
operators `xp i m`, `xm i m`, `phip i m`, `phim i m` (for the Drinfeld generators `x_{i,m}^+`,
`x_{i,m}^-`, `phi_{i,m}^+`, `phi_{i,m}^-`, where `i` is a node and `m` an integer) satisfying the
defining relations. `phi_{i,0}^+` and `phi_{i,0}^-` are invertible, but not assumed to be mutually
inverse. -/
structure Rep (q : ℂ) (V : Type) [AddCommGroup V] [Module ℂ V] where
  /-- the operators `x_{i,m}^+` -/
  xp : Fin 2 → ℤ → Module.End ℂ V
  /-- the operators `x_{i,m}^-` -/
  xm : Fin 2 → ℤ → Module.End ℂ V
  /-- the operators `phi_{i,m}^+`, coefficient of `z^m` in `phi_i^+(z)` -/
  phip : Fin 2 → ℤ → Module.End ℂ V
  /-- the operators `phi_{i,m}^-`, coefficient of `z^m` in `phi_i^-(z)` -/
  phim : Fin 2 → ℤ → Module.End ℂ V
  /-- the invertible operator `phi_{i,0}^+` -/
  kp : Fin 2 → (Module.End ℂ V)ˣ
  /-- the invertible operator `phi_{i,0}^-` -/
  km : Fin 2 → (Module.End ℂ V)ˣ
  phip_zero : ∀ i, phip i 0 = kp i
  phim_zero : ∀ i, phim i 0 = km i
  phip_neg : ∀ i m, m < 0 → phip i m = 0
  phim_pos : ∀ i m, 0 < m → phim i m = 0
  phi_comm : ∀ i j m n, Commute (phip i m) (phip j n) ∧ Commute (phip i m) (phim j n) ∧
    Commute (phim i m) (phim j n)
  phip_xp : ∀ i j a b, phip i a * xp j (b - 1) - q ^ (B i j) • (phip i (a - 1) * xp j b) =
    q ^ (B i j) • (xp j (b - 1) * phip i a) - xp j b * phip i (a - 1)
  phip_xm : ∀ i j a b, phip i a * xm j (b - 1) - q ^ (-B i j) • (phip i (a - 1) * xm j b) =
    q ^ (-B i j) • (xm j (b - 1) * phip i a) - xm j b * phip i (a - 1)
  phim_xp : ∀ i j a b, phim i a * xp j (b - 1) - q ^ (B i j) • (phim i (a - 1) * xp j b) =
    q ^ (B i j) • (xp j (b - 1) * phim i a) - xp j b * phim i (a - 1)
  phim_xm : ∀ i j a b, phim i a * xm j (b - 1) - q ^ (-B i j) • (phim i (a - 1) * xm j b) =
    q ^ (-B i j) • (xm j (b - 1) * phim i a) - xm j b * phim i (a - 1)
  xp_xm : ∀ i j a b, xp i a * xm j b - xm j b * xp i a =
    if i = j then (qi q i - (qi q i)⁻¹)⁻¹ • (phip i (a + b) - phim i (a + b)) else 0
  xp_xp : ∀ i j a b, xp i (a + 1) * xp j b - q ^ (B i j) • (xp j b * xp i (a + 1)) =
    q ^ (B i j) • (xp i a * xp j (b + 1)) - xp j (b + 1) * xp i a
  xm_xm : ∀ i j a b, xm i (a + 1) * xm j b - q ^ (-B i j) • (xm j b * xm i (a + 1)) =
    q ^ (-B i j) • (xm i a * xm j (b + 1)) - xm j (b + 1) * xm i a
  /-- Drinfeld-Serre relation for `(i, j) = (1, 2)`, `s = 1 - C_{12} = 2`, for `x^+` -/
  serre_xp_one : ∀ (m : Fin 2 → ℤ) (n : ℤ), ∑ σ : Equiv.Perm (Fin 2),
    (xp 0 (m (σ 0)) * xp 0 (m (σ 1)) * xp 1 n
      - (q ^ 2 + (q ^ 2)⁻¹) • (xp 0 (m (σ 0)) * xp 1 n * xp 0 (m (σ 1)))
      + xp 1 n * xp 0 (m (σ 0)) * xp 0 (m (σ 1))) = 0
  /-- Drinfeld-Serre relation for `(i, j) = (1, 2)`, for `x^-` -/
  serre_xm_one : ∀ (m : Fin 2 → ℤ) (n : ℤ), ∑ σ : Equiv.Perm (Fin 2),
    (xm 0 (m (σ 0)) * xm 0 (m (σ 1)) * xm 1 n
      - (q ^ 2 + (q ^ 2)⁻¹) • (xm 0 (m (σ 0)) * xm 1 n * xm 0 (m (σ 1)))
      + xm 1 n * xm 0 (m (σ 0)) * xm 0 (m (σ 1))) = 0
  /-- Drinfeld-Serre relation for `(i, j) = (2, 1)`, `s = 1 - C_{21} = 3`, for `x^+` -/
  serre_xp_two : ∀ (m : Fin 3 → ℤ) (n : ℤ), ∑ σ : Equiv.Perm (Fin 3),
    (xp 1 (m (σ 0)) * xp 1 (m (σ 1)) * xp 1 (m (σ 2)) * xp 0 n
      - (q ^ 2 + 1 + (q ^ 2)⁻¹) • (xp 1 (m (σ 0)) * xp 1 (m (σ 1)) * xp 0 n * xp 1 (m (σ 2)))
      + (q ^ 2 + 1 + (q ^ 2)⁻¹) • (xp 1 (m (σ 0)) * xp 0 n * xp 1 (m (σ 1)) * xp 1 (m (σ 2)))
      - xp 0 n * xp 1 (m (σ 0)) * xp 1 (m (σ 1)) * xp 1 (m (σ 2))) = 0
  /-- Drinfeld-Serre relation for `(i, j) = (2, 1)`, for `x^-` -/
  serre_xm_two : ∀ (m : Fin 3 → ℤ) (n : ℤ), ∑ σ : Equiv.Perm (Fin 3),
    (xm 1 (m (σ 0)) * xm 1 (m (σ 1)) * xm 1 (m (σ 2)) * xm 0 n
      - (q ^ 2 + 1 + (q ^ 2)⁻¹) • (xm 1 (m (σ 0)) * xm 1 (m (σ 1)) * xm 0 n * xm 1 (m (σ 2)))
      + (q ^ 2 + 1 + (q ^ 2)⁻¹) • (xm 1 (m (σ 0)) * xm 0 n * xm 1 (m (σ 1)) * xm 1 (m (σ 2)))
      - xm 0 n * xm 1 (m (σ 0)) * xm 1 (m (σ 1)) * xm 1 (m (σ 2))) = 0

section

variable {q : ℂ} {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The weight space `V_omega^+`, where `phi_{i,0}^+` acts as `omega(i)`. -/
noncomputable def wtp (ρ : Rep q V) (ω : Fin 2 → ℂˣ) : Submodule ℂ V :=
  ⨅ i, (ρ.phip i 0).eigenspace (ω i : ℂ)

/-- The weight space `V_omega^-`, where `phi_{i,0}^-` acts as `omega(i)^(-1)`. -/
noncomputable def wtm (ρ : Rep q V) (ω : Fin 2 → ℂˣ) : Submodule ℂ V :=
  ⨅ i, (ρ.phim i 0).eigenspace ((ω i : ℂ)⁻¹)

/-- The module is in the category `O_mu` (`mu = 0`): it is the sum of its weight spaces (for the
`phi_{i,0}^+` and for the `phi_{i,0}^-`), these are finite-dimensional, and the weights lie in a
finite union of cones `D(omega_s)`, where `omega` is in `D(omega_s)` when `omega_s omega^(-1)` is a
product of the simple roots `alpha_j = (q_i ^ C_{ij})_i = (q ^ B_{ij})_i`. -/
def InO (ρ : Rep q V) : Prop :=
  (⨆ ω, wtp ρ ω = ⊤) ∧ (⨆ ω, wtm ρ ω = ⊤) ∧
  (∀ ω, FiniteDimensional ℂ (wtp ρ ω)) ∧ (∀ ω, FiniteDimensional ℂ (wtm ρ ω)) ∧
  ∃ S : Finset (Fin 2 → ℂˣ), ∀ ω, (wtp ρ ω ≠ ⊥ ∨ wtm ρ ω ≠ ⊥) →
    ∃ ω₀ ∈ S, ∃ n : Fin 2 → ℕ, ∀ i, (ω₀ i : ℂ) = ω i * ∏ j, (q ^ (B i j)) ^ n j

/-- A subspace is a submodule when it is stable under all generators (and the inverses of
`phi_{i,0}^+`, `phi_{i,0}^-`). -/
def Stable (ρ : Rep q V) (W : Submodule ℂ V) : Prop :=
  (∀ i m, ∀ w ∈ W, ρ.xp i m w ∈ W) ∧ (∀ i m, ∀ w ∈ W, ρ.xm i m w ∈ W) ∧
  (∀ i m, ∀ w ∈ W, ρ.phip i m w ∈ W) ∧ (∀ i m, ∀ w ∈ W, ρ.phim i m w ∈ W) ∧
  (∀ i, ∀ w ∈ W, (↑(ρ.kp i)⁻¹ : Module.End ℂ V) w ∈ W) ∧
  (∀ i, ∀ w ∈ W, (↑(ρ.km i)⁻¹ : Module.End ℂ V) w ∈ W)

/-- The module is simple. -/
def Simple (ρ : Rep q V) : Prop :=
  Nontrivial V ∧ ∀ W : Submodule ℂ V, Stable ρ W → W = ⊥ ∨ W = ⊤

/-- Cauchy product of two series with operator coefficients. -/
noncomputable def conv (a b : ℕ → Module.End ℂ V) (n : ℕ) : Module.End ℂ V :=
  ∑ k ∈ Finset.range (n + 1), a k * b (n - k)

/-- The series `a(s z)`. -/
noncomputable def dil (s : ℂ) (a : ℕ → Module.End ℂ V) (n : ℕ) : Module.End ℂ V := s ^ n • a n

/-- The series `z a(z)`. -/
noncomputable def shift (a : ℕ → Module.End ℂ V) : ℕ → Module.End ℂ V
  | 0 => 0
  | n + 1 => a n

end

/-- The additional parameters `z_1', z_2'` of the truncation: nonzero scalars with
`prod_j (z_j')^(C_{ji}) = (-q_i)^(N_i) z_{i,1} ... z_{i,N_i}`. Here `N_1 = 0`, `N_2 = 1` and
`Z_2(z) = 1 - q z z_{2,1} = 1 - z`, so that the right-hand sides are `1` and `-1`. -/
def Admissible (zp : Fin 2 → ℂ) : Prop :=
  (∀ i, zp i ≠ 0) ∧ zp 0 ^ cartan 0 0 * zp 1 ^ cartan 1 0 = 1 ∧
    zp 0 ^ cartan 0 1 * zp 1 ^ cartan 1 1 = -1

/-- The structure which makes a `U_q^0(g^)`-module a module over the truncated shifted quantum affine
algebra with `lambda = omega_2^vee`, `mu = 0`, `Z_1 = 1`, `Z_2 = 1 - z` and additional parameters
`zp`: first the action of the additional generators of the adjoint version (`bp i`, `bm i` for
`phibar_i^+`, `phibar_i^-`), then the truncation series `A_i^+(z) = sum_n (Ap i n) z^n` and
`A_i^-(z) = sum_n (Am i n) z^(-n)`, characterized by their constant terms and by the formulas
`phi_1 / Z_1 = A_2(z) A_2(z q^2) / (A_1(z) A_1(z q^4))`,
`phi_2 / Z_2 = A_1(z q^2) / (A_2(z) A_2(z q^2))` (for the minus series the left-hand sides are
multiplied by `z^(N_i)`), and finally the relations of the truncation:
`A_i^+`, `A_i^-` are polynomials of degree `a_i = 1` in `z`, `z^(-1)` (because
`lambda - mu = alpha_1^vee + alpha_2^vee`), `A_{i,0}^+ A_{i,0}^- = (-q_i)^(a_i)` and
`A_i^+(z) = (z q_i^(-1))^(a_i) A_i^-(z)`. -/
structure Descent {q : ℂ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (zp : Fin 2 → ℂ) (ρ : Rep q V) where
  /-- the operators `phibar_i^+` -/
  bp : Fin 2 → (Module.End ℂ V)ˣ
  /-- the operators `phibar_i^-` -/
  bm : Fin 2 → (Module.End ℂ V)ˣ
  bp_prod : ∀ i, bp 0 ^ cartan 0 i * bp 1 ^ cartan 1 i = ρ.kp i
  bm_prod : ∀ i, bm 0 ^ cartan 0 i * bm 1 ^ cartan 1 i = ρ.km i
  b_comm : ∀ i j, Commute (bp i) (bp j) ∧ Commute (bp i) (bm j) ∧ Commute (bm i) (bm j)
  b_phi : ∀ i j m, Commute (bp i : Module.End ℂ V) (ρ.phip j m) ∧
    Commute (bp i : Module.End ℂ V) (ρ.phim j m) ∧
    Commute (bm i : Module.End ℂ V) (ρ.phip j m) ∧ Commute (bm i : Module.End ℂ V) (ρ.phim j m)
  bp_xp : ∀ i j m, bp i * ρ.xp j m = (if i = j then qi q i else 1) • (ρ.xp j m * bp i)
  bp_xm : ∀ i j m, bp i * ρ.xm j m = (if i = j then (qi q i)⁻¹ else 1) • (ρ.xm j m * bp i)
  bm_xp : ∀ i j m, bm i * ρ.xp j m = (if i = j then (qi q i)⁻¹ else 1) • (ρ.xp j m * bm i)
  bm_xm : ∀ i j m, bm i * ρ.xm j m = (if i = j then qi q i else 1) • (ρ.xm j m * bm i)
  /-- the coefficient of `z^n` in `A_i^+(z)` -/
  Ap : Fin 2 → ℕ → Module.End ℂ V
  /-- the coefficient of `z^(-n)` in `A_i^-(z)` -/
  Am : Fin 2 → ℕ → Module.End ℂ V
  Ap_zero : ∀ i, Ap i 0 = ↑(bp i)⁻¹
  Am_zero : ∀ i, Am i 0 = zp i • (↑(bm i)⁻¹ : Module.End ℂ V)
  /-- `phi_1^+(z) A_1^+(z) A_1^+(z q^4) = A_2^+(z) A_2^+(z q^2)` -/
  phip_one : ∀ n, conv (fun k => ρ.phip 0 k) (conv (Ap 0) (dil (q ^ 4) (Ap 0))) n =
    conv (Ap 1) (dil (q ^ 2) (Ap 1)) n
  /-- `phi_2^+(z) A_2^+(z) A_2^+(z q^2) = (1 - z) A_1^+(z q^2)` -/
  phip_two : ∀ n, conv (fun k => ρ.phip 1 k) (conv (Ap 1) (dil (q ^ 2) (Ap 1))) n =
    dil (q ^ 2) (Ap 0) n - shift (dil (q ^ 2) (Ap 0)) n
  /-- `phi_1^-(z) A_1^-(z) A_1^-(z q^4) = A_2^-(z) A_2^-(z q^2)` -/
  phim_one : ∀ n, conv (fun k => ρ.phim 0 (-k)) (conv (Am 0) (dil (q ^ 4)⁻¹ (Am 0))) n =
    conv (Am 1) (dil (q ^ 2)⁻¹ (Am 1)) n
  /-- `phi_2^-(z) A_2^-(z) A_2^-(z q^2) = z^(-1) (1 - z) A_1^-(z q^2)` -/
  phim_two : ∀ n, conv (fun k => ρ.phim 1 (-k)) (conv (Am 1) (dil (q ^ 2)⁻¹ (Am 1))) n =
    shift (dil (q ^ 2)⁻¹ (Am 0)) n - dil (q ^ 2)⁻¹ (Am 0) n
  Ap_deg : ∀ i n, 1 < n → Ap i n = 0
  Am_deg : ∀ i n, 1 < n → Am i n = 0
  A_norm : ∀ i, Ap i 0 * Am i 0 = (-qi q i) • (1 : Module.End ℂ V)
  A_match_zero : ∀ i, Ap i 0 = (qi q i)⁻¹ • Am i 1
  A_match_one : ∀ i, Ap i 1 = (qi q i)⁻¹ • Am i 0

/-- The module is a simple object of the category `O^lambda_{mu, Z}`: it is in `O_mu`, it is simple
and it descends to the truncation. -/
def InTrunc {q : ℂ} {V : Type} [AddCommGroup V] [Module ℂ V] (zp : Fin 2 → ℂ) (ρ : Rep q V) : Prop :=
  InO ρ ∧ Simple ρ ∧ Nonempty (Descent zp ρ)

/-- Laurent monomials in the variables `Z_{i,q^m}`, written additively: the value at `(i, m)` is the
exponent of `Z_{i,q^m}`. -/
abbrev Mon := Fin 2 × ℤ →₀ ℤ

/-- The variable `Z_{i,q^m}`. -/
noncomputable def Z (i : Fin 2) (m : ℤ) : Mon := Finsupp.single (i, m) 1

/-- The monomials of the Langlands dual `q`-character of `V^L = V_2^L(1)`:
`Z_{2,1} + Z_{2,q^2}^(-1) Z_{1,1} Z_{1,q^2} + Z_{1,1} Z_{1,q^6}^(-1) Z_{2,q^2}^(-1) Z_{2,q^4}
+ Z_{1,q^2} Z_{1,q^4}^(-1) + Z_{1,q^6}^(-1) Z_{1,q^4}^(-1) Z_{2,q^4} + Z_{2,q^6}^(-1)`. -/
def chiL : Set Mon :=
  {Z 1 0, -Z 1 2 + Z 0 0 + Z 0 2, Z 0 0 - Z 0 6 - Z 1 2 + Z 1 4, Z 0 2 - Z 0 4,
    -Z 0 6 - Z 0 4 + Z 1 4, -Z 1 6}

/-- The coefficient of `omega_i^vee` in the weight `mu_M` of a monomial `M`. -/
def wt (M : Mon) (i : Fin 2) : ℤ := M.sum fun x e => if x.1 = i then e else 0

/-- Numerator of `prod_a (1 - z a^(-1))^(u_{i,a})`, where `u_{i,a}` are the exponents of `M`. -/
noncomputable def numer (q : ℂ) (M : Mon) (i : Fin 2) : Polynomial ℂ :=
  M.prod fun x e => if x.1 = i then
    (1 - Polynomial.C (q ^ (-x.2)) * Polynomial.X) ^ e.toNat else 1

/-- Denominator of `prod_a (1 - z a^(-1))^(u_{i,a})`, where `u_{i,a}` are the exponents of `M`. -/
noncomputable def denom (q : ℂ) (M : Mon) (i : Fin 2) : Polynomial ℂ :=
  M.prod fun x e => if x.1 = i then
    (1 - Polynomial.C (q ^ (-x.2)) * Polynomial.X) ^ (-e).toNat else 1

/-- The scalar `phi_{i,Z}` by which `phi_{i,0}^+ phi_{i,0}^-` acts on the truncation. -/
noncomputable def phiZ (q : ℂ) : Fin 2 → ℂ := ![(q ^ 2)⁻¹, 1]

/-- The module has a highest `l`-weight vector of `l`-weight `Psi_M` (defined up to sign-twist): a
nonzero `v` killed by all `x_{i,m}^+` such that `phi_i^+(z) v = phi_i^-(z) v = Psi_i(z) v` with
`Psi_i(z) = c_i prod_a (1 - z a^(-1))^(u_{i,a})`, expanded at `z = 0` for `phi_i^+(z)` and at
`z = infinity` for `phi_i^-(z)`, where `c_i^2 = prod_a (-a)^(u_{i,a}) phi_{i,Z}`. The equality of
series is written after multiplication by the denominator, coefficient of `z^n` by coefficient. -/
def HasLWeight {q : ℂ} {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Rep q V) (M : Mon) : Prop :=
  ∃ v : V, v ≠ 0 ∧ (∀ i m, ρ.xp i m v = 0) ∧ ∃ c : Fin 2 → ℂ,
    (∀ i, c i ^ 2 = (M.prod fun x e => if x.1 = i then (-q ^ x.2) ^ e else 1) * phiZ q i) ∧
    (∀ i, ∀ n : ℤ, ∑ k ∈ Finset.range ((denom q M i).natDegree + 1),
      (denom q M i).coeff k • ρ.phip i (n - k) v =
        (if 0 ≤ n then c i * (numer q M i).coeff n.toNat else 0) • v) ∧
    (∀ i, ∀ n : ℤ, ∑ k ∈ Finset.range ((denom q M i).natDegree + 1),
      (denom q M i).coeff k • ρ.phim i (n - k) v =
        (if 0 ≤ n then c i * (numer q M i).coeff n.toNat else 0) • v)

/-- The two modules are isomorphic up to a sign-twist: there are signs `eps_1, eps_2` and a linear
isomorphism that intertwines `x_{i,m}^+`, `x_{i,m}^-`, `phi_{i,m}^+`, `phi_{i,m}^-` with
`x_{i,m}^+`, `eta_i x_{i,m}^-`, `eta_i phi_{i,m}^+`, `eta_i phi_{i,m}^-`, where
`eta_i = prod_j eps_j^(C_{ji})`. -/
def TwistIso {q : ℂ} {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    (ρ : Rep q V) (ρ' : Rep q V') : Prop :=
  ∃ (ε : Fin 2 → ℤˣ) (T : V ≃ₗ[ℂ] V'), ∀ (i : Fin 2) (m : ℤ) (v : V),
    T (ρ.xp i m v) = ρ'.xp i m (T v) ∧
    T (ρ.xm i m v) = ((∏ j, ε j ^ cartan j i : ℤˣ) : ℤ) • ρ'.xm i m (T v) ∧
    T (ρ.phip i m v) = ((∏ j, ε j ^ cartan j i : ℤˣ) : ℤ) • ρ'.phip i m (T v) ∧
    T (ρ.phim i m v) = ((∏ j, ε j ^ cartan j i : ℤˣ) : ℤ) • ρ'.phim i m (T v)

/-- Hernandez's conjecture in type `B_2` for `lambda = omega_2^vee`, `Z = (1, 1 - z)`, `mu = 0`.
(A) Every monomial `M` of weight `0` of the Langlands dual `q`-character is realized by a simple
module of the truncation with highest `l`-weight `Psi_M`. (B) Every simple module of the truncation
(in category `O`) has highest `l`-weight `Psi_M` for a monomial `M` of weight `0` of the Langlands
dual `q`-character, and `M` is unique. (C) Two simple modules of the truncation are isomorphic up to
sign-twist exactly when their monomials are equal; with (A) and (B) this is the bijection. -/
theorem main : ∀ (q : ℂ), q ≠ 0 → (∀ n : ℕ, 0 < n → q ^ n ≠ 1) →
    ∀ (zp : Fin 2 → ℂ), Admissible zp →
    (∀ M ∈ chiL, (∀ i, wt M i = 0) →
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (ρ : Rep q V),
        InTrunc zp ρ ∧ HasLWeight ρ M) ∧
    (∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Rep q V), InTrunc zp ρ →
      ∃! M, M ∈ chiL ∧ (∀ i, wt M i = 0) ∧ HasLWeight ρ M) ∧
    (∀ (V V' : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
      (ρ : Rep q V) (ρ' : Rep q V'), InTrunc zp ρ → InTrunc zp ρ' →
      ∀ M ∈ chiL, ∀ M' ∈ chiL, (∀ i, wt M i = 0) → (∀ i, wt M' i = 0) →
        HasLWeight ρ M → HasLWeight ρ' M' → (TwistIso ρ ρ' ↔ M = M')) := by sorry

end OMA.S_arxiv_2010_06996_c2
