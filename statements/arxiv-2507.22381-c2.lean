-- corrects: arxiv-2507.22381
import Mathlib

/-!
Interrelation among Solvable Potentials and Extensions of SWKB Quantization Condition, https://arxiv.org/abs/2507.22381
Credit: @Harry-Jing

What the source asks. Yuta Nasuda's paper ends with a conjecture: the SWKB quantization condition
(the integral of sqrt(E_n - W(x)^2) between the two solutions a, b of E_n = W(x)^2 equals n pi) holds exactly if and
only if the main part of the wave function phi_n, as well as the ground state phi_0, are expressed in terms of the
classical orthogonal polynomials.

What this edition states. A PARTIAL ANSWER: the direction from classical orthogonal polynomials to exactness, when the
ground state and the change of variable do not depend on the level. Let I be an open interval, W a superpotential on I,
phi_0 the ground state (phi_0' = - W phi_0, phi_0 > 0), eta a change of variable on I, and suppose that for the levels
k = 0, 1, ..., N (with N at least 2) the bound states of the factorized Hamiltonian - d^2/dx^2 + W^2 - W' are
phi_k = phi_0 * P_k(eta) with P_k a polynomial of degree exactly k. Then
(1) the P_k are classical in the sense of Bochner: one equation sigma P_k'' + tau P_k' + E_k P_k = 0 with
    deg sigma at most 2 and deg tau at most 1 serves all k up to N; and
(2) for every level n = 0, ..., N the solutions of W^2 = E_n in I are exactly two points a <= b (so a < b when n is at
    least 1; for n = 0 they merge in the zero of W), and the SWKB integral from a to b is exactly n pi.
Neither the form of the potential nor the energies are assumed.

Whose result. Exactness for the conventional shape-invariant potentials is known family by family (Comtet, Bandrauk and
Campbell 1985, and later authors cited in the paper). The paper obtains it by computation for its three typical
potentials, equations (3.8), (3.9) and (3.10), and transports it by changes of variables (Table 2). The uniform
statement, with the orthogonal-polynomial form of the bound states as its hypothesis, and its proof are our own.
It applies to the harmonic oscillator (eta = z), the radial oscillator (eta = z^2), the Poeschl-Teller potential
(eta = cos 2z), and, when they have at least three bound levels, to the Morse potential (eta = exp(-x)), the hyperbolic
symmetric top (eta = sinh x) and the hyperbolic Poeschl-Teller potential (eta = cosh 2x).

What the earlier statement got wrong. It was only equation (3.8), the integral for the harmonic oscillator, and said
nothing about wave functions or orthogonal polynomials.

What is NOT covered. The converse direction of the conjecture (exactness implies classical orthogonal polynomials); the
reading of the conjecture for a single level n; potentials whose prefactor changes with the level (Coulomb, Rosen-Morse,
Eckart, and the Natanzon potentials); the extended conditions of Sections 4 and 5 of the paper.

Conventions. Units with hbar = 2m = 1, as in the paper. The interval I may be bounded or unbounded. Bound states are
required to vanish at both ends of I (outside compact subsets of I they are arbitrarily small), which is the boundary
condition in all the examples above with the parameter ranges of the paper. For N = 1 the hypothesis would be no
restriction to classical polynomials, since eta could be taken to be phi_1 / phi_0; this is why N is at least 2.
-/

namespace OMA.S_arxiv_2507_22381_c2

/-- `φ` vanishes at both ends of the (bounded or unbounded) open interval `I`: for every `ε > 0` there is a compact
subset of `I` outside of which `|φ| < ε`. -/
def VanishesAtEnds (I : Set ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : Set ℝ, K ⊆ I ∧ IsCompact K ∧ ∀ x ∈ I \ K, |φ x| < ε

/-- `φ` is a bound state with energy `E` on `I` of the factorized Hamiltonian
`-d²/dx² + W² - W' = (-d/dx + W)(d/dx + W)`: a nonzero `C²` solution of the Schrödinger equation on `I` that vanishes
at both ends of `I`. -/
def IsBoundState (I : Set ℝ) (W : ℝ → ℝ) (E : ℝ) (φ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 φ I ∧ (∃ x ∈ I, φ x ≠ 0) ∧
    (∀ x ∈ I, -deriv (deriv φ) x + (W x ^ 2 - deriv W x) * φ x = E * φ x) ∧ VanishesAtEnds I φ

/-- The SWKB quantization condition holds exactly for the superpotential `W` on `I` at level `n` with energy `E`:
the solutions of `W(x)² = E` in `I` are exactly `a ≤ b`, and the integral of `√(E - W(x)²)` from `a` to `b` is `n π`. -/
def SWKBExact (I : Set ℝ) (W : ℝ → ℝ) (E : ℝ) (n : ℕ) : Prop :=
  ∃ a b : ℝ, a ≤ b ∧ {x ∈ I | W x ^ 2 = E} = {a, b} ∧
    ∫ x in a..b, Real.sqrt (E - W x ^ 2) = n * Real.pi

/-- If the bound states of levels `k = 0, …, N` (`N ≥ 2`) are `φ₀ · P_k(η)` with `deg P_k = k`, then the `P_k` are
classical polynomials (they solve one Bochner equation) and the SWKB condition is exact at every level `n ≤ N`. -/
theorem main : ∀ (I : Set ℝ) (W φ₀ η : ℝ → ℝ) (N : ℕ) (P : ℕ → Polynomial ℝ) (E : ℕ → ℝ),
    IsOpen I → I.OrdConnected → ContDiffOn ℝ 1 W I →
    (∀ x ∈ I, 0 < φ₀ x ∧ HasDerivAt φ₀ (-(W x) * φ₀ x) x) →
    ContDiffOn ℝ 2 η I → (∀ x ∈ I, deriv η x ≠ 0) →
    2 ≤ N → (∀ k ≤ N, (P k).degree = (k : WithBot ℕ)) →
    (∀ k ≤ N, IsBoundState I W (E k) (fun x => φ₀ x * (P k).eval (η x))) →
    (∃ σ τ : Polynomial ℝ, σ.natDegree ≤ 2 ∧ τ.natDegree ≤ 1 ∧
      ∀ k ≤ N, σ * Polynomial.derivative (Polynomial.derivative (P k)) +
        τ * Polynomial.derivative (P k) + Polynomial.C (E k) * P k = 0) ∧
    ∀ n ≤ N, SWKBExact I W (E n) n := by sorry

end OMA.S_arxiv_2507_22381_c2
