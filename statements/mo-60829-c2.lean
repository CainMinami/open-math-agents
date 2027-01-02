-- corrects: mo-60829
import Mathlib

/-!
MathOverflow 60829, https://mathoverflow.net/questions/60829 .
The question explicitly invites Monte Carlo estimates. We use the definition in
the question body (no repeated directed edge). Vertices may recur. A sink itself
contributes the length-zero trail. All sizes are allowed, including 20 to 160.

A Trial is a randomized program. At a draw, take one fresh uniform index and
evaluate only its continuation. The real-valued functional below specifies its
law, and is never needed to execute it. Draw depth counts random choices, not
bit operations. With adjacency lists each step needs a lookup, a length, an
indexed access, an erasure and a weight multiplication. No subset table is used.
The bound on the return value comes from the product of the outdegree
factorials. Each departure from a vertex reduces its available degree by one.
This product can be very large, so the per-trial speed bound should be
distinguished from the number of trials required for a given precision.
-/

namespace OMA.S_mo_60829_c2

abbrev Graph (n : ℕ) := Fin n → List (Fin n)

variable {n : ℕ}

def Simple (G : Graph n) : Prop :=
  ∀ v, (G v).Nodup ∧ v ∉ G v

def removeEdge (S : Graph n) (v w : Fin n) : Graph n :=
  Function.update S v ((S v).erase w)

def edges (S : Graph n) : ℕ := ∑ v, (S v).length

def orders (S : Graph n) : ℕ := ∏ v, (S v).length.factorial

/-- G records the original sinks. S records the edges still available. -/
inductive Trail (G : Graph n) : Graph n → Fin n → Type where
  | stop {S v} : G v = [] → Trail G S v
  | step {S v} (w : Fin n) : w ∈ S v → Trail G (removeEdge S v w) w → Trail G S v

abbrev AllTrails (G : Graph n) := Σ v, Trail G G v

inductive Trial where
  | ret (x : ℕ)
  | draw (d : ℕ) (hd : 0 < d) (next : Fin d → Trial)

def Trial.bind (t : Trial) (f : ℕ → Trial) : Trial :=
  match t with
  | .ret x => f x
  | .draw d h k => .draw d h fun i => (k i).bind f

noncomputable def mean (t : Trial) (f : ℕ → ℝ) : ℝ :=
  match t with
  | .ret x => f x
  | .draw d _ k => (∑ i, mean (k i) f) / (d : ℝ)

/-- Bounds on every execution branch, including branches ending in failure. -/
def Within (t : Trial) (depth width cap : ℕ) : Prop :=
  match t with
  | .ret x => x ≤ cap
  | .draw d _ k => 0 < depth ∧ d ≤ width ∧ ∀ i, Within (k i) (depth - 1) width cap

/-- Weight by the inverse probability of the sampled trail. At a dead end
with no unused exits, only an original sink earns the accumulated weight. -/
def walk (G : Graph n) : ℕ → Graph n → Fin n → ℕ → Trial
  | 0, _, v, a => .ret (if G v = [] then a else 0)
  | k+1, S, v, a =>
    if h : 0 < (S v).length then
      .draw (S v).length h fun i =>
        let w := (S v).get i
        walk G k (removeEdge S v w) w (a * (S v).length)
    else .ret (if G v = [] then a else 0)

def fromVertex (G : Graph n) (v : Fin n) : Trial := walk G (edges G) G v 1

/-- One uniform starting vertex, with its inverse probability n. -/
def fromAll (G : Graph n) : Trial :=
  if h : 0 < n then .draw n h fun v => walk G (edges G) G v n
  else .ret 0

/-- Sum of independent trials. Divide the result by r for the estimate. -/
def batch (t : Trial) : ℕ → Trial
  | 0 => .ret 0
  | r+1 => t.bind fun x => (batch t r).bind fun y => .ret (x + y)

noncomputable def mse (t : Trial) (c : ℝ) : ℝ :=
  mean t fun x => ((x : ℝ) - c)^2

noncomputable def risk (t : Trial) (r : ℕ) (c ε : ℝ) : ℝ :=
  mean (batch t r) fun x => if ε ≤ |(x : ℝ) / r - c| then 1 else 0

/-- The variance-sensitive bound can be much smaller than the a priori
bound. Neither asserts a uniform polynomial cost for small relative error. -/
def Guarantees (t : Trial) (count depth width cap : ℕ) : Prop :=
  Within t depth width cap ∧
  mean t (fun x => (x : ℝ)) = count ∧
  mse t count ≤ (count : ℝ) * ((cap : ℝ) - count) ∧
  ∀ r : ℕ, 0 < r →
    Within (batch t r) (r * depth) width (r * cap) ∧
    mean (batch t r) (fun x => (x : ℝ) / r) = count ∧
    mean (batch t r) (fun x => ((x : ℝ) / r - count)^2) = mse t count / r ∧
    ∀ ε : ℝ, 0 < ε →
      risk t r count ε ≤ mse t count / ((r : ℝ) * ε^2) ∧
      risk t r count ε ≤ (cap : ℝ)^2 / (4 * r * ε^2)

/-- Fast Monte Carlo counting, both by start and in total. For m edges a
single trial uses at most m edge draws plus at most one start draw. -/
theorem main : ∀ (n : ℕ) (G : Graph n), Simple G →
    edges G ≤ n * (n - 1) ∧ Finite (AllTrails G) ∧
    (∀ v, Guarantees (fromVertex G v) (Nat.card (Trail G G v))
      (edges G) (n - 1) (orders G)) ∧
    Guarantees (fromAll G) (Nat.card (AllTrails G))
      (edges G + 1) n (n * orders G) := by sorry

end OMA.S_mo_60829_c2
