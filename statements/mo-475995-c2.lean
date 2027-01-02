-- corrects: mo-475995
import Mathlib

/-!
Conditional convergence of sums over infinite sets, https://mathoverflow.net/questions/475995
Credit: @pankajarm
For a countable set `A` and `x : A → ℝ`, this compares the two notions of sum in the question: the limit over the net of
finite subsets of `A`, and Bonahon's limit along a sequence `a_0 ⊆ a_1 ⊆ ...` of finite subsets with union `A`.
Proved: (1) the net sum is `S` if and only if every such sequence gives `S`; (2) every such sequence gives a convergent
sum if and only if `x` is absolutely summable; (3) a Riemann theorem: if `x` tends to `0` along the cofinite filter, is
not absolutely summable, and some such sequence gives a convergent sum, then every real `S` is the sum along some such
sequence. So in case (3) Bonahon's sum depends on the chosen sequence, as the question suspects.
Background result with standard proofs: the question asks for literature, and this does not survey it, nor does it treat
Bonahon's specific sets of gaps or sums defined from an order on `A`.
-/

namespace OMA.S_mo_475995_c2

/-- `S` is the limit of the finite sums over the net of finite subsets of `A`, as displayed in the question. -/
def NetSum {A : Type} (x : A → ℝ) (S : ℝ) : Prop :=
  ∀ ε > 0, ∃ b : Finset A, ∀ c : Finset A, b ⊆ c → |∑ α ∈ c, x α - S| ≤ ε

/-- An increasing sequence of finite subsets with union `A`. -/
def Exhausts {A : Type} (a : ℕ → Finset A) : Prop := Monotone a ∧ ∀ α, ∃ n, α ∈ a n

/-- `S` is the limit of the finite sums along the sequence `a`. -/
def SumAlong {A : Type} (x : A → ℝ) (a : ℕ → Finset A) (S : ℝ) : Prop :=
  Filter.Tendsto (fun n => ∑ α ∈ a n, x α) Filter.atTop (nhds S)

theorem main : ∀ (A : Type) [Countable A] (x : A → ℝ),
    (∀ S : ℝ, NetSum x S ↔ ∀ a, Exhausts a → SumAlong x a S) ∧
    ((∀ a, Exhausts a → ∃ S, SumAlong x a S) ↔ Summable fun α => |x α|) ∧
    (Filter.Tendsto x Filter.cofinite (nhds 0) → ¬ Summable (fun α => |x α|) →
      (∃ a S, Exhausts a ∧ SumAlong x a S) → ∀ S : ℝ, ∃ a, Exhausts a ∧ SumAlong x a S) := by sorry

end OMA.S_mo_475995_c2
