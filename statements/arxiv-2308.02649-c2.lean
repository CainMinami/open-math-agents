-- corrects: arxiv-2308.02649
import Mathlib

/-!
On p-refined Friedberg-Jacquet integrals and the classical symplectic locus in the GL_{2n}
eigenvariety, https://arxiv.org/abs/2308.02649 (D. Barrera Salazar, A. Graham, C. Williams)
Credit: @Harry-Jing

What the source asks. Its Conjecture 8.4 (the local form of the p-refined Friedberg-Jacquet
conjecture of the abstract) says: let pi_p be an unramified principal series of GL_{2n}(Q_p) with
regular semisimple Satake parameter and an (eta, psi)-Shalika model, P a standard (spin) parabolic,
pi_p^P a P-refinement and chi a finite order character of conductor p^beta > 1. Then the following
are equivalent:
(1) some eigenvector phi in pi_p^P has zeta_p(u t_P^beta phi, chi, s + 1/2) nonzero for some s;
(2) (i) P is contained in the (n,n)-parabolic Q, and (ii) pi_p^P is P-spin, i.e. a functorial
transfer from GSpin_{2n+1}.

What this edition states: a PARTIAL ANSWER, namely the implication (1) => (2)(i) of that conjecture,
which the paper settles unconditionally (Corollary 9.3: if P is not contained in the (n,n)-parabolic then zeta_p(u t_P^beta phi, chi, s) = 0 for
all Iwahori-invariant phi and all s). The result is due to Barrera Salazar, Graham and Williams.

NOT covered: the implication (2) => (1), which the paper also proves (Theorem 8.8); the implication (1) => (2)(ii),
which is the part of the conjecture that is open in general; the global form of the conjecture (Conjecture 8.6) with
automorphic representations and L-values; the conjectures on symplectic families.

What the earlier statement got wrong: it stated only an auxiliary lemma on permutations preserving
pure characters, in which neither the period integral nor the refinements appear.

Generality. As in the paper's corollary the vector phi is any Iwahori-invariant vector; this contains
all the eigenvectors of the conjecture, since a P-refinement lives in the vectors invariant under the
P-parahoric subgroup, which contains the Iwahori subgroup. The corollary uses only the Shalika
equivariance, so pi is any complex representation of GL_{2n}(Q_p) with an intertwining S into the
(eta, psi)-Shalika space (unramified principal series with a Shalika model are a special case), and P
is any standard parabolic (the paper's spin parabolics are those with a palindromic composition).

Conventions.
* GL_{2n} is indexed by `Fin n ⊕ Fin n`, so that matrices are written in n x n blocks; the place of an
  index in 1, ..., 2n (counted from 0) is given by `finSumFinEquiv`.
* The standard parabolic of type (m_1, ..., m_r) is given by a composition c of n + n.
* psi has conductor Z_p, which is what the proof in the paper uses.
* The local integral is int_{GL_n(Q_p)} W(diag(x,1)) chi(det x) |det x|^(s - 1/2) dx, for dx any Haar
  measure. In general it converges only for Re s large and is then continued to all s. Two forms of
  (1) are therefore treated, neither of which depends on the value that Lean gives to a divergent
  integral. First: zeta is an entire function Z which for Re s large is the absolutely convergent
  integral (the character chi is ramified, so there is no L-factor and no pole), and Z (s + 1/2) is
  nonzero for some s. Second: some coefficient of zeta as a Laurent series in p^(-s) is nonzero, that
  is, the integral over some shell |det x| = p^m is nonzero; these integrals over shells always
  converge absolutely, which is part of the statement.
-/

open MeasureTheory Matrix

namespace OMA.S_arxiv_2308_02649_c2

/-- The group `GL_{2n}(ℚ_p)`, in `n × n` blocks. -/
abbrev G (p : ℕ) [Fact p.Prime] (n : ℕ) : Type := GL (Fin n ⊕ Fin n) ℚ_[p]

/-- The block diagonal element `diag(a, b)` of `GL_{2n}(ℚ_p)`, for `a, b ∈ GL_n(ℚ_p)`. -/
noncomputable def diagPair {p : ℕ} [Fact p.Prime] {n : ℕ} (a b : GL (Fin n) ℚ_[p]) : G p n where
  val := fromBlocks a.val 0 0 b.val
  inv := fromBlocks a.inv 0 0 b.inv
  val_inv := by simp [fromBlocks_multiply]
  inv_val := by simp [fromBlocks_multiply]

/-- The block unipotent element `[1, X; 0, 1]` of `GL_{2n}(ℚ_p)`, for `X ∈ M_n(ℚ_p)`. -/
noncomputable def unip {p : ℕ} [Fact p.Prime] {n : ℕ} (X : Matrix (Fin n) (Fin n) ℚ_[p]) : G p n where
  val := fromBlocks 1 X 0 1
  inv := fromBlocks 1 (-X) 0 1
  val_inv := by simp [fromBlocks_multiply]
  inv_val := by simp [fromBlocks_multiply]

/-- The longest Weyl element `w_n`: ones on the antidiagonal and zeros elsewhere. -/
noncomputable def wLong (p : ℕ) [Fact p.Prime] (n : ℕ) : Matrix (Fin n) (Fin n) ℚ_[p] :=
  Matrix.of fun i j => if j = Fin.rev i then 1 else 0

/-- The element `u = [1, -w_n; 0, 1]` of `GL_{2n}(ℚ_p)`. -/
noncomputable def u (p : ℕ) [Fact p.Prime] (n : ℕ) : G p n := unip (-wLong p n)

/-- The number (from `0`) of the block of the composition `c = (m_1, ..., m_r)` of `2n` that contains
a given index of `GL_{2n}`. -/
def blockOf {n : ℕ} (c : Composition (n + n)) (a : Fin n ⊕ Fin n) : ℕ := c.index (finSumFinEquiv a)

/-- The standard parabolic `P` of type `c = (m_1, ..., m_r)`: the block upper triangular matrices. -/
def parabolic (p : ℕ) [Fact p.Prime] {n : ℕ} (c : Composition (n + n)) : Set (G p n) :=
  {g | ∀ a b, blockOf c b < blockOf c a → g.val a b = 0}

/-- The `(n,n)`-parabolic `Q`: the matrices whose lower left `n × n` block vanishes. -/
def parabolicQ (p : ℕ) [Fact p.Prime] (n : ℕ) : Set (G p n) :=
  {g | ∀ i j : Fin n, g.val (Sum.inr i) (Sum.inl j) = 0}

/-- The element `t_P = diag(p^(r-1) I_{m_1}, ..., p I_{m_{r-1}}, I_{m_r})` of the torus, for `P` of type
`c = (m_1, ..., m_r)`. -/
noncomputable def tP (p : ℕ) [Fact p.Prime] {n : ℕ} (c : Composition (n + n)) : G p n where
  val := diagonal fun a => (p : ℚ_[p]) ^ (c.length - 1 - blockOf c a)
  inv := diagonal fun a => ((p : ℚ_[p]) ^ (c.length - 1 - blockOf c a))⁻¹
  val_inv := by
    have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    simp [diagonal_mul_diagonal, hp]
  inv_val := by
    have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    simp [diagonal_mul_diagonal, hp]

/-- The Iwahori subgroup of `GL_{2n}(ℚ_p)`: the elements of `GL_{2n}(ℤ_p)` that are upper triangular
modulo `p`. -/
def iwahori (p : ℕ) [Fact p.Prime] (n : ℕ) : Set (G p n) :=
  {g | (∀ a b, ‖g.val a b‖ ≤ 1) ∧ (∀ a b, ‖g.inv a b‖ ≤ 1) ∧
    ∀ a b : Fin n ⊕ Fin n, finSumFinEquiv b < finSumFinEquiv a → ‖g.val a b‖ < 1}

/-- The additive character `ψ` of `ℚ_p` has conductor `ℤ_p`: it is trivial on `x ℤ_p` exactly when
`x ∈ ℤ_p`. -/
def HasConductorZp {p : ℕ} [Fact p.Prime] (ψ : AddChar ℚ_[p] ℂ) : Prop :=
  ∀ x : ℚ_[p], (∀ y : ℚ_[p], ‖y‖ ≤ 1 → ψ (x * y) = 1) ↔ ‖x‖ ≤ 1

/-- The multiplicative character `χ` of `ℚ_pˣ` has conductor `p^β`: `β` is the smallest `k` such that
`χ` is trivial on the units of `ℤ_p` congruent to `1` modulo `p^k`. -/
def HasConductor {p : ℕ} [Fact p.Prime] (χ : ℚ_[p]ˣ →* ℂˣ) (β : ℕ) : Prop :=
  (∀ x : ℚ_[p]ˣ, ‖x.val‖ = 1 → ‖x.val - 1‖ ≤ (p : ℝ) ^ (-(β : ℤ)) → χ x = 1) ∧
  ∀ k < β, ∃ x : ℚ_[p]ˣ, ‖x.val‖ = 1 ∧ ‖x.val - 1‖ ≤ (p : ℝ) ^ (-(k : ℤ)) ∧ χ x ≠ 1

/-- `S` is an intertwining of the representation `π` of `GL_{2n}(ℚ_p)` into its `(η, ψ)`-Shalika model:
`S` is equivariant for right translation, `(S (π(g) φ))(x) = (S φ)(x g)`, and each function `W = S φ`
satisfies `W(diag(h, h) [1, X; 0, 1] g) = η(det h) ψ(tr X) W(g)`. -/
def IsShalikaIntertwining {p : ℕ} [Fact p.Prime] {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (G p n) V) (η : ℚ_[p]ˣ →* ℂˣ) (ψ : AddChar ℚ_[p] ℂ)
    (S : V →ₗ[ℂ] (G p n → ℂ)) : Prop :=
  (∀ (g : G p n) (φ : V) (x : G p n), S (π g φ) x = S φ (x * g)) ∧
  ∀ (h : GL (Fin n) ℚ_[p]) (X : Matrix (Fin n) (Fin n) ℚ_[p]) (φ : V) (g : G p n),
    S φ (diagPair h h * unip X * g) =
      (η (GeneralLinearGroup.det h) : ℂ) * ψ (trace X) * S φ g

/-- The integrand `W(diag(x, 1)) χ(det x) |det x|^(s - 1/2)` of the local Friedberg-Jacquet integral. -/
noncomputable def integrand {p : ℕ} [Fact p.Prime] {n : ℕ} (χ : ℚ_[p]ˣ →* ℂˣ) (W : G p n → ℂ) (s : ℂ)
    (x : GL (Fin n) ℚ_[p]) : ℂ :=
  W (diagPair x 1) * (χ (GeneralLinearGroup.det x) : ℂ) *
    ((‖(GeneralLinearGroup.det x).val‖ : ℝ) : ℂ) ^ (s - 1 / 2)

/-- `Z` is the local Friedberg-Jacquet zeta function `s ↦ ζ_p(W, χ, s)`: the entire function which for
`Re s` large is the absolutely convergent integral
`∫_{GL_n(ℚ_p)} W(diag(x, 1)) χ(det x) |det x|^(s - 1/2) dx`. -/
def IsZeta {p : ℕ} [Fact p.Prime] {n : ℕ} [MeasurableSpace (GL (Fin n) ℚ_[p])]
    (μ : Measure (GL (Fin n) ℚ_[p])) (χ : ℚ_[p]ˣ →* ℂˣ) (W : G p n → ℂ) (Z : ℂ → ℂ) : Prop :=
  Differentiable ℂ Z ∧ ∃ σ : ℝ, ∀ s : ℂ, σ < s.re →
    Integrable (integrand χ W s) μ ∧ Z s = ∫ x, integrand χ W s x ∂μ

/-- The shell `|det x| = p^m` in `GL_n(ℚ_p)`. -/
def shell (p : ℕ) [Fact p.Prime] (n : ℕ) (m : ℤ) : Set (GL (Fin n) ℚ_[p]) :=
  {x | ‖(GeneralLinearGroup.det x).val‖ = (p : ℝ) ^ m}

/-- The implication (1) => (2)(i) of the local conjecture: if the twisted local Friedberg-Jacquet
integral `ζ_p(u t_P^β φ, χ, s + 1/2)` is nonzero for some Iwahori-invariant vector `φ` and some `s`, then
`P` is contained in the `(n,n)`-parabolic `Q`. The second and third clauses give the same for the
coefficients of the zeta function as a series in `p^(-s)`: they are given by absolutely convergent
integrals over the shells `|det x| = p^m`, and if one of them is nonzero then `P ⊆ Q`. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ)
    [MeasurableSpace (GL (Fin n) ℚ_[p])] [BorelSpace (GL (Fin n) ℚ_[p])]
    (μ : Measure (GL (Fin n) ℚ_[p])) [μ.IsHaarMeasure]
    (c : Composition (n + n))
    (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (G p n) V)
    (η : ℚ_[p]ˣ →* ℂˣ) (ψ : AddChar ℚ_[p] ℂ) (_ : HasConductorZp ψ)
    (S : V →ₗ[ℂ] (G p n → ℂ)) (_ : IsShalikaIntertwining π η ψ S)
    (χ : ℚ_[p]ˣ →* ℂˣ) (_ : IsOfFinOrder χ) (β : ℕ) (_ : 1 ≤ β) (_ : HasConductor χ β),
    ((∃ φ : V, (∀ k ∈ iwahori p n, π k φ = φ) ∧
        ∃ Z : ℂ → ℂ, IsZeta μ χ (S (π (u p n * tP p c ^ β) φ)) Z ∧ ∃ s : ℂ, Z (s + 1 / 2) ≠ 0) →
      parabolic p c ⊆ parabolicQ p n) ∧
    (∀ φ : V, (∀ k ∈ iwahori p n, π k φ = φ) → ∀ (s : ℂ) (m : ℤ),
      IntegrableOn (integrand χ (S (π (u p n * tP p c ^ β) φ)) s) (shell p n m) μ) ∧
    ((∃ φ : V, (∀ k ∈ iwahori p n, π k φ = φ) ∧ ∃ (s : ℂ) (m : ℤ),
        ∫ x in shell p n m, integrand χ (S (π (u p n * tP p c ^ β) φ)) s x ∂μ ≠ 0) →
      parabolic p c ⊆ parabolicQ p n) := by sorry

end OMA.S_arxiv_2308_02649_c2
