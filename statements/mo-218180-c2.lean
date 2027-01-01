-- corrects: mo-218180
import Mathlib

/-!
# Vertex optimization with an exact value oracle on the full cube

MathOverflow 218180, https://mathoverflow.net/questions/218180

For the general convex function question we use deterministic adaptive
value queries, with arbitrary computation between queries. The answer
may minimize the vertex restriction or beat the given threshold. Even
under a promise that the threshold is attainable, some input needs at
least 2^n - 1 queries. This does not address explicit matrix inputs.
-/

namespace OMA.S_mo_218180_c2

abbrev Vertex (n : ℕ) := Fin n → Bool

def vertex {n : ℕ} (v : Vertex n) : Fin n → ℝ :=
  fun i => if v i then 1 else -1

def cube (n : ℕ) : Set (Fin n → ℝ) :=
  Set.Icc (fun _ => -1) (fun _ => 1)

inductive Tree (n : ℕ) where
  | answer (v : Vertex n)
  | query (x : ↥(cube n)) (next : ℝ → Tree n)

/-- Output vertex and number of oracle calls on this input. -/
def Tree.run {n : ℕ} (g : (Fin n → ℝ) → ℝ) : Tree n → Vertex n × ℕ
  | .answer v => (v, 0)
  | .query x next =>
    let r := (next (g x.val)).run g
    (r.1, r.2 + 1)

def InstanceOK {n : ℕ} (c : ℝ) (g : (Fin n → ℝ) → ℝ) : Prop :=
  ConvexOn ℝ (cube n) g ∧ ∃ v : Vertex n, g (vertex v) < c

theorem main : ∀ (n : ℕ) (c : ℝ) (t : Tree n),
    (∀ g, InstanceOK c g →
      (∀ w : Vertex n, g (vertex (t.run g).1) ≤ g (vertex w)) ∨
        g (vertex (t.run g).1) < c) →
    ∃ g, InstanceOK c g ∧ 2 ^ n - 1 ≤ (t.run g).2 := by sorry

end OMA.S_mo_218180_c2
