-- corrects: arxiv-2104.04626
import Mathlib

/-!
Structural fixed-point theorems, https://arxiv.org/abs/2104.04626
Brian Rabern, Landon Rabern

Question: "It remains an open question what relations of reference between collections of sentences afford the structure
necessary for paradoxicality -- these are the so-called 'dangerous' directed graphs." A directed graph is dangerous if
some map f from truth assignments to truth assignments has no fixed point, where the value f(x)(v) depends only on the
values of x at the out-neighbours of v. The paper settles locally finite graphs and leaves infinite out-degree open.

Partial answer, with no finiteness condition, on graphs of any size:
(1) a transitive directed graph is dangerous if and only if it has an infinite forward walk v0 -> v1 -> v2 -> ...;
(2) for every directed graph without an infinite forward walk, each f respecting the graph has exactly one fixed point;
(3) hence a graph is dangerous as soon as it contains (on some of its vertices, using some of its edges) a transitive
graph with an infinite forward walk, for example the graph of Yablo's paradox, n -> m for n < m.

What stays open: graphs that have an infinite forward walk but contain no directed cycle and no such transitive subgraph
need not be dangerous (locally finite acyclic ones are not); a description of the dangerous ones is not given here.
The parent was the locally finite case, Theorem 3 of the paper. (1) generalises Yablo's argument, and (2) is recursion
along the edges. We did not check whether (1) is stated in the literature.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2104_04626_c2

/-- The value of `f x` at `v` depends only on the values of `x` at the out-neighbours of `v`. -/
def Respects {V : Type} (E : V → V → Prop) (f : (V → Bool) → V → Bool) : Prop :=
  ∀ v x y, (∀ w, E v w → x w = y w) → f x v = f y v

/-- Definition 1 of the paper. -/
def Dangerous {V : Type} (E : V → V → Prop) : Prop :=
  ∃ f : (V → Bool) → V → Bool, Respects E f ∧ ∀ x, f x ≠ x

/-- There is an infinite forward walk. -/
def HasRay {V : Type} (E : V → V → Prop) : Prop :=
  ∃ p : ℕ → V, ∀ n, E (p n) (p (n + 1))

theorem main :
    (∀ (V : Type) (E : V → V → Prop), (∀ a b c, E a b → E b c → E a c) → (Dangerous E ↔ HasRay E)) ∧
    (∀ (V : Type) (E : V → V → Prop), ¬ HasRay E →
      ∀ f : (V → Bool) → V → Bool, Respects E f → ∃! x, f x = x) ∧
    (∀ (V W : Type) (E : V → V → Prop) (D : W → W → Prop) (i : W → V), Function.Injective i →
      (∀ a b, D a b → E (i a) (i b)) → (∀ a b c, D a b → D b c → D a c) → HasRay D → Dangerous E) ∧
    Dangerous (fun n m : ℕ => n < m) := by sorry

end OMA.S_arxiv_2104_04626_c2
