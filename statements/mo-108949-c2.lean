-- corrects: mo-108949
import Mathlib

/-!
Various definitions of recursion from ordinal machines, https://mathoverflow.net/questions/108949
Credit: @Harry-Jing

What the source asks (MAIN QUESTION, asked by Gro-Tsen): let `α` be an ordinal and `κ` the smallest recursively
regular (= admissible) ordinal `> α`. Is it true that any total function `κ^r → κ` which can be computed by a
general `(∞,κ)`-machine without extra parameters can in fact be computed by a general `(∞,0)`-machine from the
only parameter `α`?

What this edition states: the question itself (kind A), with its answer, which is NO. Already for `α = ω₁`, the
first uncountable ordinal, there is a total function of two arguments on the next recursively regular ordinal `κ`
which a general `(∞,κ)`-machine computes without parameters and which no general `(∞,0)`-machine computes from
the parameter `ω₁`. The thread has no answer; the statement and the proof are the author's own. The phenomenon
behind it is known in E-recursion theory: the least E-closed ordinal above `ω₁` lies strictly below the next
admissible one (Sacks, Higher Recursion Theory, Part D), because divergence of a computation has a witness below `κ`.

What was wrong before: the earlier statement defined admissible ordinals through a constructible hierarchy in
which every level was empty, so admissible had collapsed to limit ordinal and `κ` was the next limit ordinal above
`α`, not the next admissible one. Here recursively regular is defined directly, as in the ordinal recursion theory
which the source follows: `κ` is infinite and no function computed by a general `(∞,κ)`-machine with parameters
below `κ` maps an ordinal `ρ < κ` cofinally into `κ`.

Not covered: the BONUS QUESTION (primitive machines), and the positive cases (for which `α` the answer is yes,
for instance `α = ω`). That recursively regular is equivalent to `L_κ` being a model of Kripke-Platek set theory is
a classical theorem which is neither used nor proved here.

Conventions. Ordinals are `Ordinal.{0}`. Programs are imperative; all variables hold ordinals.
* Basic operations: `const` (assign a natural number) and `op` (copy, successor, predecessor, sum, product,
  pairing and the two projections); comparison is the command `ifLt`. The predecessor of a non-successor is itself.
  The standard bijection between `Ord^2` and `Ord` is the pairing of Gödel (order the pairs by maximum, then first
  coordinate, then second coordinate).
* `forLoop i y c` runs `c` for all `i` below the value of `y` at entry. At limit times every variable is the lim sup of
  its earlier values. (The source remarks that an early exit from these loops is an optional convenience.)
* `lamLoop i w c` loops over all `i < λ`; it is interrupted as soon as the variable `w` is nonzero at the end of an
  iteration, and if this never happens the program does not terminate. A `(∞,0)`-machine has no such loop (`NoLam`).
* A general machine is a list of procedures which may call each other and themselves without restriction;
  `call x f y` assigns to `x` the value returned by procedure `f` on the input `y` (tuples are passed through the
  pairing). `Exec` is the least relation closed under the rules, so a run that does not terminate has no result.
* A procedure finds its inputs in the variables `0, 1, 2, …`, all others being `0`, and returns the variable `0`.
-/

namespace OMA.S_mo_108949_c2

/-- The key of the well-ordering of pairs of ordinals: the maximum, then the first coordinate, then the second. -/
noncomputable def gkey (p : Ordinal.{0} × Ordinal.{0}) : Ordinal.{0} ×ₗ Ordinal.{0} ×ₗ Ordinal.{0} :=
  toLex (max p.1 p.2, toLex (p.1, p.2))

/-- The standard bijection `Ord × Ord → Ord` (Gödel pairing): `gpair p` is the least ordinal greater than `gpair q` for
every pair `q` that comes before `p`. -/
noncomputable def gpair : Ordinal.{0} × Ordinal.{0} → Ordinal.{0} :=
  (InvImage.wf gkey wellFounded_lt).fix
    (fun p ih => sInf {o : Ordinal.{0} | ∀ (q : Ordinal.{0} × Ordinal.{0}) (h : gkey q < gkey p), ih q h < o})

/-- The inverse of the pairing function. -/
noncomputable def gunpair (o : Ordinal.{0}) : Ordinal.{0} × Ordinal.{0} :=
  Function.invFun gpair o

/-- Predecessor: the least `a` with `o ≤ a + 1`. So `a + 1` has predecessor `a`, and an ordinal that is not a
successor is its own predecessor. -/
noncomputable def opred (o : Ordinal.{0}) : Ordinal.{0} :=
  sInf {a : Ordinal.{0} | o ≤ a + 1}

/-- `β` is a limit ordinal (nonzero and not a successor). -/
def IsLim (β : Ordinal.{0}) : Prop :=
  β ≠ 0 ∧ ∀ γ < β, γ + 1 < β

/-- The lim sup of `u γ` as `γ` tends to `β` from below: the least ordinal that bounds `u γ` for all sufficiently
large `γ < β`. -/
noncomputable def olimsup (u : Ordinal.{0} → Ordinal.{0}) (β : Ordinal.{0}) : Ordinal.{0} :=
  sInf {o : Ordinal.{0} | ∃ δ < β, ∀ γ, δ ≤ γ → γ < β → u γ ≤ o}

/-- A machine state: the values of the variables `0, 1, 2, …`. -/
abbrev State : Type 1 := ℕ → Ordinal.{0}

/-- The basic operations on ordinals. -/
inductive Op : Type
  /-- the first operand -/
  | copy : Op
  /-- successor of the first operand -/
  | succ : Op
  /-- predecessor of the first operand -/
  | pred : Op
  /-- sum -/
  | add : Op
  /-- product -/
  | mul : Op
  /-- pair -/
  | pair : Op
  /-- first component of the first operand -/
  | fst : Op
  /-- second component of the first operand -/
  | snd : Op

/-- The value of a basic operation; the unary ones ignore the second operand. -/
noncomputable def Op.val : Op → Ordinal.{0} → Ordinal.{0} → Ordinal.{0}
  | .copy, a, _ => a
  | .succ, a, _ => a + 1
  | .pred, a, _ => opred a
  | .add, a, b => a + b
  | .mul, a, b => a * b
  | .pair, a, b => gpair (a, b)
  | .fst, a, _ => (gunpair a).1
  | .snd, a, _ => (gunpair a).2

/-- Commands of the programming language. Variables and procedures are named by natural numbers. -/
inductive Cmd : Type
  /-- `x := n` for a natural number `n` -/
  | const (x n : ℕ) : Cmd
  /-- `x := o(y, z)` for a basic operation `o` -/
  | op (o : Op) (x y z : ℕ) : Cmd
  /-- `c ; d` -/
  | seq (c d : Cmd) : Cmd
  /-- `if x < y then c else d` -/
  | ifLt (x y : ℕ) (c d : Cmd) : Cmd
  /-- `for i < y do c`, the bound being the value of `y` at entry -/
  | forLoop (i y : ℕ) (c : Cmd) : Cmd
  /-- `for i < λ do c`, interrupted as soon as `w ≠ 0` after an iteration; there is no other way to leave it -/
  | lamLoop (i w : ℕ) (c : Cmd) : Cmd
  /-- `x := f(y)`: call procedure number `f`, possibly recursively, on the value of `y` -/
  | call (x f y : ℕ) : Cmd

/-- The state in which a procedure starts on the inputs `args`: variable `k` holds the `k`-th input, every other
variable is `0`. -/
def initState (args : List Ordinal.{0}) : State :=
  fun k => args.getD k 0

/-- The state at a limit time `β` of a loop whose states at earlier times are `s γ`: every variable is the lim sup
of its earlier values. -/
noncomputable def limState (s : Ordinal.{0} → State) (β : Ordinal.{0}) : State :=
  fun v => olimsup (fun γ => s γ v) β

/-- Big-step semantics. `Exec lam P c σ τ` means: in the program `P` (a list of procedure bodies), with `lam` as the bound
of `lamLoop`, the command `c` started in state `σ` terminates in state `τ`. This is the least such relation. In the
loop rules `s β` is the state before iteration `β`, and iteration `β` starts by assigning `β` to the loop variable. -/
inductive Exec (lam : Ordinal.{0}) (P : List Cmd) : Cmd → State → State → Prop
  | const (x n : ℕ) (σ : State) : Exec lam P (Cmd.const x n) σ (Function.update σ x (n : Ordinal.{0}))
  | op (o : Op) (x y z : ℕ) (σ : State) : Exec lam P (Cmd.op o x y z) σ (Function.update σ x (o.val (σ y) (σ z)))
  | seq {c d : Cmd} {σ σ₁ τ : State} : Exec lam P c σ σ₁ → Exec lam P d σ₁ τ → Exec lam P (Cmd.seq c d) σ τ
  | ifTrue {x y : ℕ} {c d : Cmd} {σ τ : State} : σ x < σ y → Exec lam P c σ τ → Exec lam P (Cmd.ifLt x y c d) σ τ
  | ifFalse {x y : ℕ} {c d : Cmd} {σ τ : State} : ¬ σ x < σ y → Exec lam P d σ τ → Exec lam P (Cmd.ifLt x y c d) σ τ
  | forLoop {i y : ℕ} {c : Cmd} {σ : State} (s : Ordinal.{0} → State) :
      s 0 = σ →
      (∀ β, β < σ y → Exec lam P c (Function.update (s β) i β) (s (β + 1))) →
      (∀ β, β ≤ σ y → IsLim β → s β = limState s β) →
      Exec lam P (Cmd.forLoop i y c) σ (s (σ y))
  | lamLoop {i w : ℕ} {c : Cmd} {σ : State} (s : Ordinal.{0} → State) (θ : Ordinal.{0}) :
      θ < lam →
      s 0 = σ →
      (∀ β, β ≤ θ → Exec lam P c (Function.update (s β) i β) (s (β + 1))) →
      (∀ β, β ≤ θ → IsLim β → s β = limState s β) →
      (∀ β, β < θ → s (β + 1) w = 0) →
      s (θ + 1) w ≠ 0 →
      Exec lam P (Cmd.lamLoop i w c) σ (s (θ + 1))
  | call {x f y : ℕ} {body : Cmd} {σ τ : State} :
      P[f]? = some body →
      Exec lam P body (initState [σ y]) τ →
      Exec lam P (Cmd.call x f y) σ (Function.update σ x (τ 0))

/-- The general `(∞,lam)`-machine given by the program `P` and its procedure `f` terminates on the inputs `args` with
output `out`. -/
def Computes (lam : Ordinal.{0}) (P : List Cmd) (f : ℕ) (args : List Ordinal.{0}) (out : Ordinal.{0}) : Prop :=
  ∃ (body : Cmd) (τ : State), P[f]? = some body ∧ Exec lam P body (initState args) τ ∧ τ 0 = out

/-- The command does not use the loop over the fixed ordinal `λ`. -/
def NoLam : Cmd → Prop
  | .lamLoop _ _ _ => False
  | .seq c d => NoLam c ∧ NoLam d
  | .ifLt _ _ c d => NoLam c ∧ NoLam d
  | .forLoop _ _ c => NoLam c
  | _ => True

/-- `κ` is recursively regular (= admissible): `κ` is infinite, and whenever `ρ < κ` and `g : ρ → κ` is computed by a
general `(∞,κ)`-machine with parameters `ps` below `κ`, the values of `g` are bounded below `κ`. -/
def RecReg (κ : Ordinal.{0}) : Prop :=
  Ordinal.omega0 ≤ κ ∧
  ∀ (P : List Cmd) (f : ℕ) (ps : List Ordinal.{0}) (ρ : Ordinal.{0}) (g : Ordinal.{0} → Ordinal.{0}),
    ρ < κ → (∀ p ∈ ps, p < κ) →
    (∀ π < ρ, g π < κ ∧ Computes κ P f (π :: ps) (g π)) →
    ∃ δ < κ, ∀ π < ρ, g π < δ

/-- The answer to the MAIN QUESTION is no, for `α = ω₁`. -/
theorem main :
    ∃ κ : Ordinal.{0}, IsLeast {κ' : Ordinal.{0} | Ordinal.omega 1 < κ' ∧ RecReg κ'} κ ∧
      ∃ F : (Fin 2 → Ordinal.{0}) → Ordinal.{0},
        (∀ x : Fin 2 → Ordinal.{0}, (∀ i, x i < κ) → F x < κ) ∧
        (∃ (P : List Cmd) (f : ℕ), ∀ x : Fin 2 → Ordinal.{0}, (∀ i, x i < κ) →
          Computes κ P f (List.ofFn x) (F x)) ∧
        ¬ ∃ (Q : List Cmd) (g : ℕ), (∀ c ∈ Q, NoLam c) ∧
          ∀ x : Fin 2 → Ordinal.{0}, (∀ i, x i < κ) →
            Computes 0 Q g (Ordinal.omega 1 :: List.ofFn x) (F x) := by sorry

end OMA.S_mo_108949_c2
