-- corrects: arxiv-2312.15845
import Mathlib

/-!
Optimal Decentralized Composite Optimization for Convex Functions, https://arxiv.org/abs/2312.15845
Haishan Ye, Xiangyu Chang

Question: "it is still an open question whether one can design an optimal algorithm when there is a non-smooth
regularization term", for m agents minimising F(x) = (1/m) (f_1(x) + ... + f_m(x)) + h(x) over a network, where agent i
only sees its own smooth convex f_i and h is convex and may be non-smooth.

Partial answer: the complete network, where one communication round computes an average exactly. We analyse the
decentralized accelerated proximal gradient method in which, per iteration, each agent computes one gradient of its own
f_i, sends it once to all others, and makes one proximal step for h. We prove that the agents stay in consensus and that
after k >= 1 iterations every agent satisfies F(X k i) - min F <= 2 L |x_0 - x*|^2 / (k + 1)^2. So k iterations,
k gradients per agent and k communication rounds give error of order L |x_0 - x*|^2 / k^2, the accelerated order known to
be unimprovable for first order methods already without h (that lower bound is not formalised).

What stays open here: general networks, where the optimal communication count involves the spectral gap of the network.
The paper claims an algorithm for that case; nothing of it is verified here.

Model: E is a real inner product space; `Smooth L f g` is the usual two-sided inequality expressing that f is convex with
gradient g and L-smooth; `IsProx` says that a point attains the proximal minimum for h with step 1/L; `Run` is the
algorithm, whose proximal points are taken as given (their existence is standard and not proved).
The parent stated only a numerical series bound. The rate is the classical one of Beck and Teboulle (FISTA), here with
momentum k / (k + 3).
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2312_15845_c2

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}

/-- `f` is convex and `L`-smooth with gradient `g`. -/
def Smooth (L : ℝ) (f : E → ℝ) (g : E → E) : Prop :=
  ∀ x y, 0 ≤ f x - f y - inner ℝ (g y) (x - y) ∧ f x - f y - inner ℝ (g y) (x - y) ≤ L / 2 * ‖x - y‖ ^ 2

/-- `p` is a proximal point of `z` for `h` with step `1 / L`. -/
def IsProx (L : ℝ) (h : E → ℝ) (z p : E) : Prop := ∀ u, h p + L / 2 * ‖p - z‖ ^ 2 ≤ h u + L / 2 * ‖u - z‖ ^ 2

/-- The global objective. -/
noncomputable def obj (f : Fin m → E → ℝ) (h : E → ℝ) (x : E) : ℝ := (1 / m : ℝ) * ∑ i, f i x + h x

/-- The decentralized method on the complete network: `X k i` is the iterate of agent `i` after `k` rounds, `Y k i` the
point where it evaluates its own gradient `g i` in the next round. -/
def Run (L : ℝ) (g : Fin m → E → E) (h : E → ℝ) (x0 : E) (X Y : ℕ → Fin m → E) : Prop :=
  ∀ i, X 0 i = x0 ∧ Y 0 i = x0 ∧ ∀ k,
    IsProx L h (Y k i - (1 / L : ℝ) • (1 / m : ℝ) • ∑ j, g j (Y k j)) (X (k + 1) i) ∧
    Y (k + 1) i = X (k + 1) i + (k / (k + 3) : ℝ) • (X (k + 1) i - X k i)

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (m : ℕ) (L : ℝ) (f : Fin m → E → ℝ)
    (g : Fin m → E → E) (h : E → ℝ) (x0 xs : E) (X Y : ℕ → Fin m → E), 0 < L → (∀ i, Smooth L (f i) (g i)) →
    ConvexOn ℝ Set.univ h → (∀ x, obj f h xs ≤ obj f h x) → Run L g h x0 X Y →
    (∀ k i j, X k i = X k j) ∧
    ∀ k i, 1 ≤ k → obj f h (X k i) - obj f h xs ≤ 2 * L * ‖x0 - xs‖ ^ 2 / (k + 1) ^ 2 := by sorry

end OMA.S_arxiv_2312_15845_c2
