-- corrects: mo-157299
import Mathlib

/-!
Sufficient conditions for MathOverflow 157299, in arbitrary finite dimension.
The local cone function compares pairs of states. Its nonnegative cone
projects injectively onto a scalar coordinate u. The basin selects one
side of this cone, and the corresponding spherical cap leads to the sink.
No unstable manifold or connecting trajectory is supplied.

Example motivating the hypotheses (Euclidean product metric):
u' = u(1-u²)/(1+u²), v' = -v, with v a vector, a = (0,0), b = (1,0).
The basin is u > 0. On the ball of radius 1/4 the scalar drift has
derivative at least 1/2. Thus Q = (Δu)² - ‖Δv‖² has time derivative
at least the squared distance. The latter is at least exp(-2t) times
its initial value, giving the growth estimate with c = 1/4.
-/
namespace OMA.S_mo_157299_c2
open Set Filter Topology Metric

structure Flow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : E → E) where
  run : ℝ → E → E
  zero_time : ∀ x, run 0 x = x
  add_time : ∀ s t x, run (s+t) x = run s (run t x)
  cont : Continuous (fun p : ℝ × E => run p.1 p.2)
  ode : ∀ t x, HasDerivAt (fun s => run s x) (F (run t x)) t

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → E}

def Basin (p : Flow F) (b : E) : Set E :=
  {x | Tendsto (fun t => p.run t x) atTop (𝓝 b)}

def Stable (p : Flow F) (b : E) : Prop :=
  ∀ U ∈ 𝓝 b, ∃ V ∈ 𝓝 b, ∀ t : ℝ, 0 ≤ t → p.run t '' V ⊆ U

def Connect (p : Flow F) (a b x : E) : Prop :=
  Tendsto (fun t => p.run t x) atBot (𝓝 a) ∧ x ∈ Basin p b

/-- Local growth along pairs of trajectories staying in the ball.
For example Q can be a difference of squared expanding and transverse norms. -/
structure Cone (p : Flow F) (a b : E) (r : ℝ) where
  u : E → ℝ
  cu : Continuous u
  ua : u a = 0
  Q : E → E → ℝ
  cq : Continuous (fun z : E × E => Q z.1 z.2)
  lower : ∀ x ∈ closedBall a r, ∀ y ∈ closedBall a r, -(2*r)^2 ≤ Q x y
  diag : ∀ x ∈ closedBall a r, Q x x = 0
  separate : ∀ x ∈ closedBall a r, ∀ y ∈ closedBall a r, 0 ≤ Q x y → u x = u y → x = y
  c : ℝ
  pos : 0 < c
  growth : ∀ x y (t : ℝ), 0 ≤ t →
    (∀ s ∈ Icc 0 t, p.run s x ∈ closedBall a r) →
    (∀ s ∈ Icc 0 t, p.run s y ∈ closedBall a r) →
    Q x y + min t 1 * c * dist x y ^ 2 ≤ Q (p.run t x) (p.run t y)
  side : ∀ x ∈ closedBall a r, x ∈ Basin p b → 0 ≤ u x
  cap : ∀ x ∈ sphere a r, 0 ≤ Q x a → 0 ≤ u x → x ∈ Basin p b

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (F : E → E) (p : Flow F) (a b : E),
    (∀ t, p.run t a = a) → (∀ t, p.run t b = b) →
    Basin p b ∈ 𝓝 b → Stable p b → a ∈ frontier (Basin p b) →
    ∀ r : ℝ, 0 < r → r < dist b a → Cone p a b r →
    ¬ Stable p a ∧ ∃ x, Connect p a b x ∧
      ∀ y, Connect p a b y → ∃ t, p.run t x = y := by sorry

end OMA.S_mo_157299_c2
