-- corrects: mo-46708
import Mathlib

/-!
MathOverflow 46708, Yaroslav Bulatov. We characterize uniform finite spin
models with symmetric polynomial edge weights. The criterion is a linear
moment feasibility test for each choice of three integers q, d, B.
A coordinate is an unordered pair of spins and a degree below d. A signed
occurrence selects one endpoint of the interval [-B,B] for that coefficient.
Repeated occurrences are allowed. No independence or product form is imposed
on the unknown moments. The graph rows use only signed counts of decorations
and the given polynomial values. The example counts induced edges in subsets.
-/
namespace OMA.S_mo_46708_c2
open Polynomial
noncomputable section

abbrev Parameter := (n : ℕ) → SimpleGraph (Fin n) → ℝ[X]
abbrev Edge {n : ℕ} (G : SimpleGraph (Fin n)) :=
  {e : Fin n × Fin n // e.1 < e.2 ∧ G.Adj e.1 e.2}

open Classical in
def spin {n q : ℕ} (W : Sym2 (Fin q) → ℝ[X]) (G : SimpleGraph (Fin n)) : ℝ[X] :=
  ∑ l : Fin n → Fin q, ∏ e : Edge G, W s(l e.val.1, l e.val.2)

def HasModel (q : ℕ) (f : Parameter) : Prop :=
  ∃ W : Sym2 (Fin q) → ℝ[X], ∀ n G, spin W G = f n G

abbrev Coord (q d : ℕ) := Sym2 (Fin q) × Fin d
abbrev Word (q d : ℕ) := Multiset (Coord q d × Bool)

open Classical in
def marks {n q d : ℕ} {G : SimpleGraph (Fin n)} (l : Fin n → Fin q)
    (a : Edge G → Fin d × Bool) : Word q d :=
  (Finset.univ : Finset (Edge G)).val.map fun e =>
    ((s(l e.val.1, l e.val.2), (a e).1), (a e).2)

def term {d : ℕ} (B : ℕ) (x : ℝ) (a : Fin d × Bool) : ℝ :=
  (if a.2 then (B : ℝ) else -(B : ℝ)) * x ^ a.1.val

open Classical in
def rows {q d : ℕ} (B : ℕ) (m : Word q d → ℝ) {n : ℕ}
    (G : SimpleGraph (Fin n)) (x : ℝ) (t : Word q d) : ℝ :=
  ∑ l : Fin n → Fin q, ∑ a : Edge G → Fin d × Bool,
    (∏ e, term B x (a e)) * m (t + marks l a)

def Feasible (q d B : ℕ) (f : Parameter) : Set (Word q d → ℝ) :=
  {m | m 0 = 1 ∧ (∀ t, 0 ≤ m t) ∧
    (∀ i t, m ((i,true) ::ₘ t) + m ((i,false) ::ₘ t) = m t) ∧
    ∀ n (G : SimpleGraph (Fin n)) x t, rows B m G x t = eval x (f n G) * m t}

open Classical in
def induced : Parameter := fun n G =>
  ∑ S : Finset (Fin n), (X : ℝ[X]) ^
    (Finset.univ.filter fun e : Edge G => e.val.1 ∈ S ∧ e.val.2 ∈ S).card

theorem main :
    (∀ (q : ℕ) (f : Parameter), HasModel q f ↔
      ∃ d B : ℕ, (Feasible q d B f).Nonempty) ∧
    HasModel 2 induced := by sorry

end
end OMA.S_mo_46708_c2
