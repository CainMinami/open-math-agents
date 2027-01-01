-- corrects: mo-279158
import Mathlib

/-!
MathOverflow 279158. We use the bounded-occurrence version of ETH as an
explicit hypothesis. A uniform RAM program has finitely many labelled
instructions, indirect addressing, addition and truncated subtraction.
Each step can read a constant number of input cells. On formulas the
compatibility test is a constant-cost macro on two literal records.
The graph input has 3m vertices numbered in triples, with no restriction
on edges between or within triples. Restricting to these orders suffices
for a lower bound. The initial registers contain m and the target t (set to m in the reduction).
Each signed literal occurs at most twice. Subexponential time is measured
in clauses. The graph program receives neither k nor a decomposition.
The bound is required for every valid upper bound k on boolean-width.

The width promise uses a binary decomposition with at most 2^k distinct
neighborhood unions per cut. We transfer arbitrary parameter bounds,
specialize to single exponential dependence, and contrast the unrestricted
FPT envelope with a double exponential example.
-/

namespace OMA.S_mo_279158_c2
open Finset Filter
noncomputable section
open scoped Classical

abbrev V (m : ℕ) := Fin m × Fin 3
abbrev Formula (m : ℕ) := V m → Fin (3*m) × Bool

variable {m : ℕ}

def Opp (F : Formula m) (x y : V m) : Prop :=
  (F x).1 = (F y).1 ∧ (F x).2 ≠ (F y).2

def Bounded (F : Formula m) : Prop :=
  ∀ v b, (univ.filter fun x => F x = (v,b)).card ≤ 2

def Sat (F : Formula m) : Prop :=
  ∃ a : Fin (3*m) → Bool, ∀ i : Fin m, ∃ j : Fin 3,
    a (F (i,j)).1 = (F (i,j)).2

abbrev Graph (m : ℕ) := SimpleGraph (V m)

def CoFour (G : Graph m) : Prop :=
  ∀ x, (univ.filter fun y => y ≠ x ∧ ¬ G.Adj x y).card ≤ 4

def Clique (G : Graph m) (t : ℕ) : Prop :=
  ∃ s : Finset (V m), s.card = t ∧ (s : Set (V m)).Pairwise G.Adj

def cut (G : Graph m) (s : Finset (V m)) : ℕ :=
  (s.powerset.image fun a => a.biUnion fun x =>
    sᶜ.filter fun y => G.Adj x y).card

inductive Tree (G : Graph m) (k : ℕ) : Finset (V m) → Prop
  | leaf (s) (small : s.card ≤ 1) (bound : cut G s ≤ 2^k) : Tree G k s
  | join (s t) (disj : Disjoint s t) (left : Tree G k s) (right : Tree G k t)
      (bound : cut G (s ∪ t) ≤ 2^k) : Tree G k (s ∪ t)

abbrev Mem := ℕ → ℕ
abbrev Input := ℕ → ℕ → ℕ → ℕ → ℕ

def lookupV (m i j : ℕ) : Option (V m) :=
  if hi : i < m then if hj : j < 3 then some (⟨i,hi⟩,⟨j,hj⟩) else none else none

def matrix (G : Graph m) : Input := fun i j u v =>
  match lookupV m i j, lookupV m u v with
  | some x, some y => if G.Adj x y then 1 else 0
  | _, _ => 0

def compatible (F : Formula m) : Input := fun i j u v =>
  match lookupV m i j, lookupV m u v with
  | some x, some y => if x.1 ≠ y.1 ∧ ¬ Opp F x y then 1 else 0
  | _, _ => 0

def literal (F : Formula m) : Input := fun i j _ _ =>
  match lookupV m i j with
  | some x => 1 + 2 * (F x).1.val + (F x).2.toNat
  | none => 0

inductive Op
  | const (n : ℕ)
  | add (i j : ℕ)
  | sub (i j : ℕ)
  | load (i : ℕ)
  | query (i j u v : ℕ)
  | record (i j : ℕ)

def eval (q r : Input) (a : Mem) : Op → ℕ
  | .const n => n
  | .add i j => a i + a j
  | .sub i j => a i - a j
  | .load i => a (a i)
  | .query i j u v => q (a i) (a j) (a u) (a v)
  | .record i j => r (a i) (a j) 0 0

inductive Instr
  | halt (b : Bool)
  | branch (i ifZero ifNonzero : ℕ)
  | store (addr : ℕ) (op : Op) (next : ℕ)

abbrev Program := List Instr

def run (p : Program) (q r : Input) : ℕ → ℕ → Mem → Option Bool
  | 0, _, _ => none
  | fuel+1, pc, a =>
    match p[pc]? with
    | none => none
    | some (.halt b) => some b
    | some (.branch i z nz) => run p q r fuel (if a i = 0 then z else nz) a
    | some (.store i op pc') =>
      run p q r fuel pc' (Function.update a (a i) (eval q r a op))

def init (m t : ℕ) : Mem := fun i => if i = 0 then m else if i = 1 then t else 0

def Subexp (T : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, ∀ᶠ m in atTop, T m ^ d ≤ 2^m

def BoundedETH : Prop :=
  ¬ ∃ (p : Program) (T : ℕ → ℕ), Subexp T ∧
    ∀ (m : ℕ) (F : Formula m), Bounded F →
      run p (compatible F) (literal F) (T m) 0 (init m m) = some (decide (Sat F))

def Solves (p : Program) (f : ℕ → ℕ) (c : ℕ) : Prop :=
  ∀ (m : ℕ) (G : Graph m) (t k : ℕ), t ≤ 3*m → CoFour G → Tree G k univ →
    run p (matrix G) (fun _ _ _ _ => 0) (f k * (3*m+1)^c) 0 (init m t) =
      some (decide (Clique G t))

def K (m : ℕ) := Nat.clog 2 (1 + 16 * (3*m))

theorem main :
    (∀ p f c, Solves p f c → ∃ q : Program, ∀ m (F : Formula m), Bounded F →
      run q (compatible F) (literal F) (f (K m) * (3*m+1)^c) 0 (init m m) =
        some (decide (Sat F))) ∧
    (BoundedETH → ¬ ∃ (p : Program) (a b c : ℕ), Solves p (fun k => a * 2^(b*k)) c) ∧
    (∀ m, 2^(K m) ≤ 2 * (1 + 16 * (3*m))) ∧
    ¬ Subexp (fun m => 2^(2^(K m) : ℕ)) := by sorry

end
end OMA.S_mo_279158_c2
