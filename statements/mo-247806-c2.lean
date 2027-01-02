-- corrects: mo-247806
import Mathlib

/-!
MathOverflow 247806. We take the continuation data for P as given in the
question, with S the actual singular set and c its nonzero log coefficients.
This avoids assuming that a list of candidate singularities has no cancellations.
The result works for any such data. Branches are continued by finite chains
of connected open charts. Allowing meromorphic charts even in the upper
bound ensures that an isolated pole cannot hide a further continuation.
-/
namespace OMA.S_mo_247806_c2

open Filter Topology

noncomputable def P (s : ℂ) : ℂ :=
  ∑' n : ℕ, if (n + 2).Prime then 1 / ((n : ℂ) + 2) ^ s else 0

noncomputable def C (s : ℂ) : ℂ :=
  ∑' n : ℕ, if (n + 2).Prime then 0 else 1 / ((n : ℂ) + 2) ^ s

/-- A reachable meromorphic germ, starting at 2. Values at a single
point are immaterial to a meromorphic germ. -/
inductive Branch (F : ℂ → ℂ) : ℂ → (ℂ → ℂ) → Prop where
  | start : Branch F 2 F
  | change {a f g} : Branch F a f → f =ᶠ[𝓝[≠] a] g → Branch F a g
  | chart {a b f U} : Branch F a f → IsOpen U → IsPreconnected U →
      a ∈ U → b ∈ U → MeromorphicOn f U → Branch F b f

/-- Maximal projected domain, including regularity of every branch.
In particular no chain reaches any point of the imaginary axis. -/
def Maximal (F : ℂ → ℂ) (S : Set ℂ) : Prop :=
  ∀ a : ℂ, ((∃ f, Branch F a f) ↔ 0 < a.re ∧ a ∉ S) ∧
    ∀ f, Branch F a f → ∃ g, AnalyticAt ℂ g a ∧ f =ᶠ[𝓝[≠] a] g

/-- Local logarithmic model with a possible additional pole at 1.
At every nearby punctured point a local determination of log is used. -/
def LogModel (F : ℂ → ℂ) (a c r : ℂ) : Prop :=
  ∃ A : ℂ → ℂ, AnalyticAt ℂ A a ∧
    ∀ᶠ w in 𝓝[≠] a, ∃ L : ℂ → ℂ, AnalyticAt ℂ L w ∧
      (∀ᶠ z in 𝓝 w, Complex.exp (L z) = z - a) ∧
      Branch F w (fun z => A z + c * L z + r / (z - 1))

theorem main :
    (∀ a f, Branch P a f ↔ Branch C a (fun z => riemannZeta z - 1 - f z)) ∧
    Tendsto (fun z => (z - 1) * riemannZeta z) (𝓝[≠] 1) (𝓝 1) ∧
    ∀ (S : Set ℂ) (c : ℂ → ℂ), 1 ∈ S → Maximal P S →
      (∀ a ∈ S, 0 < a.re ∧ c a ≠ 0 ∧ LogModel P a (c a) 0) →
      Maximal C S ∧ (∀ a ∈ S, LogModel C a (-c a) 1) := by
  sorry

end OMA.S_mo_247806_c2
