-- corrects: arxiv-2112.04451
import Mathlib

/-!
Relativized depth: what is settled about K-trivial oracles, https://arxiv.org/abs/2112.04451
Credit: @Harry-Jing

What the source asks. Bienvenu, Delle Rose and Merkle (Relativized depth, last section, An open question about
K-trivial oracles) call a set `X` deep relative to an oracle `A` if for every computable time bound `t` the
difference `K^{A,t}(X|n) - K^A(X|n)` tends to infinity, and ask: let `A` be K-trivial; does `A`-depth always strictly
imply depth, or do `A`-depth and depth always coincide, or does the answer depend on the oracle? Their abstract says
that the class of sets deep relative to a K-trivial oracle is the same as, or strictly contained in, the class of
deep sets, that the former case applies to computable oracles, and that it is open which of the two possibilities can
occur for noncomputable K-trivial oracles.

What this edition states: a PARTIAL ANSWER, namely the part which the paper settles.
(1) For every oracle `A` that is low for K (the property equivalent to K-triviality through which the paper argues),
`A` is K-trivial and every `A`-deep set is deep; equivalently every shallow set is `A`-shallow, the theorem of that
section. So only two of the four conceivable relations between the two classes are left: equal, or `A`-deep strictly
inside deep.
(2) For every computable oracle `A` (which is low for K and K-trivial) the two classes coincide. So `A`-depth does not
strictly imply depth for every K-trivial `A`.
(0) Both statements are for an arbitrary universal prefix-free oracle machine, as in the paper, and the first clause
says that such a machine exists, so they are not vacuous.

Whose result: the theorem and the remark on computable oracles are by Bienvenu, Delle Rose and Merkle (link above).

NOT covered: the open problem itself, that is whether equality or strict inclusion occurs when `A` is K-trivial and
not computable. Also not covered: the theorem of Nies (Lowness properties and randomness, 2005) that every K-trivial
set is low for K. The paper quotes it to pass from K-trivial to low for K; here the hypothesis in (1) is low for K
itself, and only the easy converse, low for K implies K-trivial, is part of the statement.

The earlier statement was the Space Lemma for martingales, a cited tool which mentions neither depth nor oracles.

Conventions. Strings are `List Bool`; sets and oracles are functions `ℕ → Bool`; `X|n` is `pre X n`. An oracle machine
is given by a computable map `M`, where `M α ρ` is the output, if any, on program `ρ` after `α.length` steps when the
oracle begins with `α`: after `s` steps a machine has seen at most the first `s` bits of its oracle. Outputs persist,
and a program that has halted has been read, which takes at least as many steps as its length. The paper assumes that
the universal machine simulates every other one with quadratic loss of time and notes that the notions do not depend
on the choice of the universal machine; here any loss bounded by a computable function of the number of steps is
allowed. Unrelativized notions are those for the empty oracle. Complexities take values in `ℕ∞`, with value
`⊤` when no program works within the time bound. The complexity `K(n)` of a number is that of the string `1^n`.
-/

namespace OMA.S_arxiv_2112_04451_c2

/-- `X|n`, the string of the first `n` bits of the set `X`. -/
def pre (X : ℕ → Bool) (n : ℕ) : List Bool := (List.range n).map X

/-- Oracle machines with a step counter: `M α ρ = some x` says that on program `ρ`, with an oracle beginning with `α`,
the machine has halted with output `x` after `α.length` steps. -/
structure IsOracleMachine (M : List Bool → List Bool → Option (List Bool)) : Prop where
  /-- the machine is effective -/
  computable : Computable₂ M
  /-- a computation that has halted keeps its output when more steps (and more of the oracle) are allowed -/
  persists : ∀ α β ρ x, M α ρ = some x → M (α ++ β) ρ = some x
  /-- the program is read bit by bit -/
  reads : ∀ α ρ x, M α ρ = some x → ρ.length ≤ α.length

/-- For every oracle, no program on which `M` halts is a proper prefix of another one. -/
def IsPrefixFree (M : List Bool → List Bool → Option (List Bool)) : Prop :=
  ∀ α ρ ρ' x x', M α ρ = some x → M α ρ' = some x' → ρ <+: ρ' → ρ = ρ'

/-- `M` with oracle `A` halts on program `ρ` with output `x`. -/
def Halts (M : List Bool → List Bool → Option (List Bool)) (A : ℕ → Bool) (ρ x : List Bool) : Prop :=
  ∃ s, M (pre A s) ρ = some x

/-- `U` is a universal prefix-free oracle machine: for every prefix-free oracle machine `M` there is a string `τ` such
that, for every oracle `A`, `U^A(τρ) = M^A(ρ)` for all `ρ`, and `U` needs at most `h s` steps where `M` needs `s`, for
some computable nondecreasing function `h` that depends only on `M`. -/
structure IsUniversal (U : List Bool → List Bool → Option (List Bool)) : Prop where
  /-- it is an oracle machine -/
  machine : IsOracleMachine U
  /-- it is prefix-free -/
  prefixFree : IsPrefixFree U
  /-- it simulates all prefix-free oracle machines -/
  simulates : ∀ M, IsOracleMachine M → IsPrefixFree M → ∃ τ : List Bool, ∃ h : ℕ → ℕ,
    Computable h ∧ Monotone h ∧ ∀ A : ℕ → Bool, ∀ ρ x,
      (Halts U A (τ ++ ρ) x ↔ Halts M A ρ x) ∧
      ∀ s, M (pre A s) ρ = some x → U (pre A (h s)) (τ ++ ρ) = some x

/-- `K^A(σ)`, the length of a shortest program for `σ` with oracle `A`. -/
noncomputable def K (U : List Bool → List Bool → Option (List Bool)) (A : ℕ → Bool) (σ : List Bool) : ℕ∞ :=
  ⨅ ρ ∈ {ρ : List Bool | Halts U A ρ σ}, (ρ.length : ℕ∞)

/-- `K^{A,t}(σ)`, the length of a shortest program for `σ` with oracle `A` that halts within `t(|σ|)` steps. -/
noncomputable def Kt (U : List Bool → List Bool → Option (List Bool)) (A : ℕ → Bool) (t : ℕ → ℕ)
    (σ : List Bool) : ℕ∞ :=
  ⨅ ρ ∈ {ρ : List Bool | U (pre A (t σ.length)) ρ = some σ}, (ρ.length : ℕ∞)

/-- The empty oracle. -/
def emptyOracle : ℕ → Bool := fun _ => false

/-- `X` is deep relative to the oracle `A`: for every computable time bound `t` (total, nondecreasing), the difference
`K^{A,t}(X|n) - K^A(X|n)` tends to infinity. -/
def DeepRel (U : List Bool → List Bool → Option (List Bool)) (A X : ℕ → Bool) : Prop :=
  ∀ t : ℕ → ℕ, Computable t → Monotone t →
    ∀ c : ℕ, ∀ᶠ n in Filter.atTop, K U A (pre X n) + c ≤ Kt U A t (pre X n)

/-- `X` is deep (Bennett): deep relative to the empty oracle. -/
def Deep (U : List Bool → List Bool → Option (List Bool)) (X : ℕ → Bool) : Prop := DeepRel U emptyOracle X

/-- `A` is K-trivial: `K(A|n) ≤ K(n) + c` for some constant `c` and all `n`. -/
def KTrivial (U : List Bool → List Bool → Option (List Bool)) (A : ℕ → Bool) : Prop :=
  ∃ c : ℕ, ∀ n, K U emptyOracle (pre A n) ≤ K U emptyOracle (List.replicate n true) + c

/-- `A` is low for K: `K(σ) ≤ K^A(σ) + c` for some constant `c` and all strings `σ`. -/
def LowForK (U : List Bool → List Bool → Option (List Bool)) (A : ℕ → Bool) : Prop :=
  ∃ c : ℕ, ∀ σ, K U emptyOracle σ ≤ K U A σ + c

theorem main :
    (∃ U, IsUniversal U) ∧
    ∀ U, IsUniversal U →
      (∀ A, LowForK U A → KTrivial U A ∧ ∀ X, DeepRel U A X → Deep U X) ∧
      (∀ A, Computable A → LowForK U A ∧ KTrivial U A ∧ ∀ X, DeepRel U A X ↔ Deep U X) := by sorry

end OMA.S_arxiv_2112_04451_c2
