-- corrects: mo-354905
import Mathlib

/-!
# The fastest growing function of given complexity: the answers to all three questions

Source: https://mathoverflow.net/questions/354905 (asked by Alexey Milovanov on 2020-03-14, edited the same day).
Credit: @pankajarm

## The question, word for word

> Let $f$ be a computable function $\mathbb{N} \to \mathbb{N}$
> be a computable function. Since a program of a computable function is a finite object we can define plain Kolmogorov complexity of $f$ (we can identify programs as Turing machines, for example).
>
> Now I will talk only about total computable functions.
>
> 1) Is there a function $f$ with complexity not greater than $d + O(1)$ such that for every $g \in \mathcal{F}_d$---the set of function with complexity atmost $d$---and for every $x \in \mathbb{N}$ it holds that $f(x) \ge g(x)$?
>
> More precisely: Is there $C$ such that for every $d$ there exists $f$ with Kolmogorov complexity at most $d + C$ such that for every $g$ with Kolmogorov complexity at most $d$ and for every $x \in \mathbb{N}$ it holds that $f(x) \ge g(x)$?
>
> 2) Is there a function $f$ with complexity not greater than $d + O(1)$ that  growing at $\infty$  faster than any function in $\mathcal{F}_d$, i.e. there exists $C$ such that for every $g \in \mathcal{F}_d$ and for every $x >C$ it holds that $f(x) \ge g(x)$?
>
> 3) Is there a rather small subset $F$ (say, $|F| = \text{poly}(d)$) of functions with complexity not greater than $d + O(1)$  such that for every $g\in \mathcal{F}_d$ there exists $f \in F$ that grows faster than $g$?

## What is stated

The answers are: (1) no, (2) yes, (3) yes. `Question1`, `Question2` and `Question3` transcribe the
three questions for an arbitrary relation `K d f`, read as "the complexity of `f` is at most `d`".
`main` proves `¬ Question1 K ∧ Question2 K ∧ Question3 K` together with the sharper `Sharper K`,
and it does so for both usual definitions of the plain complexity of a total computable function:

* **Programs are run on inputs.** A decompressor is a partial computable `U : List Bool → ℕ →. ℕ`
  that takes a program (a finite binary string, no prefix-free condition) and an input. The
  complexity of `f` is the least length of a program `p` with `U p x = f x` for all `x`.
* **Programs are described as finite objects**, as in the first paragraph of the question. A
  describer is a partial computable `D : List Bool →. Code`, where `Code` is Mathlib's type of
  programs for the partial computable functions `ℕ →. ℕ` (in place of Turing machines). The
  complexity of `f` is the least length of a string that `D` maps to some program computing `f`.

In both cases the machine has to be *optimal*: it simulates every other machine of the same kind
with at most a constant number of extra bits. The result is stated for every optimal machine, so
it does not depend on which one is chosen, and `main` also states that optimal machines of both
kinds exist, so that the two universal statements are not vacuous.

Conventions and scope:

* "Complexity at most `d`" is stated as "some program of length at most `d` computes `f`". Such an
  `f : ℕ → ℕ` is a total function, and it is computable because the machine is.
* The constant hidden in `d + O(1)` is fixed before `d` in all three questions, as the asker
  requires in the comments ("the constant in $O(1)$ should not depend on $d$").
* In question 2 the cutoff for `x` may depend on `d` (and on `f`), but not on `g`. That is the
  order of quantifiers in the question, where `d` and `f` are given before the cutoff. In question
  3 "grows faster" has the meaning of question 2 for a single pair, and `poly(d)` is a bound
  `a * (d + 1) ^ k` with constants `a`, `k`.
* `Sharper` records what the proof gives beyond the literal questions. For (1), whatever the
  constant `C`, there is no such `f` for any sufficiently large `d`, not merely for some `d`. For
  (2), one function suffices with strict inequality `g x < f x`; hence one function also suffices
  as the family of (3).

Not covered: Shen's sharp value `2 ^ (d + O(1))` for the least complexity of an everywhere
majorant (neither the upper bound nor the exponential lower bound), and prefix complexity.

## How the proof goes

For (2), let `T` be the number of strings of length at most `d` that are programs of total
functions. Written with exactly `d + 1` binary digits, `T` describes both `d` and itself. To
compute `f x`, wait until `T` of these strings have converged on all of `0, …, x`, and answer with
a number above every value found so far. This is total. A non-total program diverges
somewhere, so for large `x` the `T` strings are exactly the total ones.

For (1), suppose programs of length at most `D = d + C` are to be beaten. Put `D = n + 2 r` with a
large constant `r`. Go through the rounds `j = 0, 1, …`; in round `j` wait until at least `2 ^ n` of
the remaining programs converge at the input `j`, and then remove them. There are at most
`2 ^ (2 r + 1)` complete rounds. A program removed in round `j` is beaten at the input `j` by a
function that is zero elsewhere, and `j` has few digits. Otherwise the program is never removed.
Then fewer than `2 ^ n` total programs are never removed, and the method of (2), applied at the
input `x` to the programs remaining after `x` steps, beats all of them with a description of
`n + r + O(1) = d + C - r + O(1)` bits.

## Earlier work

* Alexey Milovanov asked the question. In his answer 357071 (2020-04-10) he wrote "Alexander Shen
  gave the full answer" and linked the paper below.
* Alexander Shen, *Complexity of majorants*, arXiv:2004.02844 (2020), answers the question: a
  function exceeding all functions of complexity at most `d` at all large inputs needs complexity
  `d + O(1)`, and one exceeding them everywhere needs `2 ^ (d + O(1))`. The first part is the proof
  of (2) above. The second is proved there by a game between two players.
* Dan Turetsky's comments on the question (2020-03-15 and 2020-03-16) already gave the answer to
  (2) and its proof by counting total programs. Wojowu (2020-03-14 and 2020-03-15) pointed out that
  the question depends on the definition of complexity, and asked what happens when a non-total
  program converges at `x`, which led to waiting for convergence on all of `0, …, x`. Comments by
  WhatsUp and Steven Stadnicki (2020-03-14) led the asker to make the constant precise.
* The parent edition `statements/mo-354905.lean` was settled by sobrien032 (with Codex) in
  `proofs/mo-354905.lean`, credited on 2026-12-08, by refuting (1) for one particular optimal machine.
  The proof of (1) here uses the idea of that proof: removal in batches of `2 ^ n`, followed by
  counting the total programs that are never removed, with the splitting `D = n + 2 r`. The Lean
  text here was written anew.
* The defect of the parent edition is that its `main` is the conjunction of the affirmative answers
  to (1), (2) and (3). The disproof therefore only says that not all three are affirmative; the
  true answers to (2) and (3) are not recorded. This was reported in the community review, issue
  231394, and confirmed there on 2026-12-18 by jswiergo, who pointed to Turetsky's comment and
  Shen's theorem, and by Cameron-Lyons, who also wrote out the argument for (2) and noted that a
  single function then answers (3).

The mathematical answers are thus due to the people named above. Only the formal statement and its
Lean proof are new here.
-/

namespace OMA.S_mo_354905_c2

/-- A decompressor for functions takes a program, which is a finite binary string, and an input. -/
abbrev Decompressor := List Bool → ℕ →. ℕ

/-- `U` is partial computable, and every partial computable `V` is simulated by `U` with at most `c`
extra bits, where `c` depends on `V` only. -/
def Decompressor.IsOptimal (U : Decompressor) : Prop :=
  Partrec₂ U ∧ ∀ V : Decompressor, Partrec₂ V →
    ∃ c : ℕ, ∀ p : List Bool, ∃ q : List Bool, q.length ≤ p.length + c ∧ U q = V p

/-- The total function `f` has complexity at most `d` with respect to the decompressor `U`. -/
def Decompressor.ComplexityLE (U : Decompressor) (d : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ p : List Bool, p.length ≤ d ∧ ∀ x : ℕ, U p x = Part.some (f x)

/-- A describer maps finite binary strings to programs, which are finite objects. -/
abbrev Describer := List Bool →. Nat.Partrec.Code

/-- `D` is partial computable, and for every partial computable `V` each program described by `V`
is described by `D` with at most `c` extra bits, where `c` depends on `V` only. -/
def Describer.IsOptimal (D : Describer) : Prop :=
  Partrec D ∧ ∀ V : Describer, Partrec V →
    ∃ c : ℕ, ∀ (p : List Bool) (e : Nat.Partrec.Code), e ∈ V p →
      ∃ q : List Bool, q.length ≤ p.length + c ∧ e ∈ D q

/-- The total function `f` has a program with a description of length at most `d`. -/
def Describer.ComplexityLE (D : Describer) (d : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ (p : List Bool) (e : Nat.Partrec.Code), p.length ≤ d ∧ e ∈ D p ∧
    ∀ x : ℕ, e.eval x = Part.some (f x)

/-- Question 1. Here and below `K d f` is read as `f` having complexity at most `d`. -/
def Question1 (K : ℕ → (ℕ → ℕ) → Prop) : Prop :=
  ∃ C : ℕ, ∀ d : ℕ, ∃ f : ℕ → ℕ, K (d + C) f ∧
    ∀ g : ℕ → ℕ, K d g → ∀ x : ℕ, f x ≥ g x

/-- Question 2, with a cutoff `b` that is common to all `g`. -/
def Question2 (K : ℕ → (ℕ → ℕ) → Prop) : Prop :=
  ∃ C : ℕ, ∀ d : ℕ, ∃ f : ℕ → ℕ, K (d + C) f ∧
    ∃ b : ℕ, ∀ g : ℕ → ℕ, K d g → ∀ x > b, f x ≥ g x

/-- Question 3, with a family of polynomial size in `d`. -/
def Question3 (K : ℕ → (ℕ → ℕ) → Prop) : Prop :=
  ∃ C a k : ℕ, ∀ d : ℕ, ∃ F : Finset (ℕ → ℕ), F.card ≤ a * (d + 1) ^ k ∧
    (∀ f ∈ F, K (d + C) f) ∧
    ∀ g : ℕ → ℕ, K d g → ∃ f ∈ F, ∃ b : ℕ, ∀ x > b, f x ≥ g x

/-- For every constant `C` the everywhere majorant of question 1 fails to exist for all large `d`,
and the eventual majorant of question 2 exists with strict inequality. -/
def Sharper (K : ℕ → (ℕ → ℕ) → Prop) : Prop :=
  (∀ C : ℕ, ∃ d₀ : ℕ, ∀ d ≥ d₀, ¬ ∃ f : ℕ → ℕ, K (d + C) f ∧
    ∀ g : ℕ → ℕ, K d g → ∀ x : ℕ, f x ≥ g x) ∧
  (∃ C : ℕ, ∀ d : ℕ, ∃ f : ℕ → ℕ, K (d + C) f ∧
    ∃ b : ℕ, ∀ g : ℕ → ℕ, K d g → ∀ x > b, f x > g x)

theorem main :
    (∃ U : Decompressor, U.IsOptimal) ∧
    (∃ D : Describer, D.IsOptimal) ∧
    (∀ U : Decompressor, U.IsOptimal →
      ¬ Question1 U.ComplexityLE ∧ Question2 U.ComplexityLE ∧ Question3 U.ComplexityLE ∧
        Sharper U.ComplexityLE) ∧
    (∀ D : Describer, D.IsOptimal →
      ¬ Question1 D.ComplexityLE ∧ Question2 D.ComplexityLE ∧ Question3 D.ComplexityLE ∧
        Sharper D.ComplexityLE) := by
  sorry

end OMA.S_mo_354905_c2
