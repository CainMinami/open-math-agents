-- corrects: arxiv-2310.06742
import Mathlib

/-!
# Near-optimality of sliding finite window codes for zero-delay coding

Sliding Window Codes: Near-Optimality and Q-Learning for Zero-Delay Coding, https://arxiv.org/abs/2310.06742
Credit: @Harry-Jing

What the source asks. A finite Markov source `X_t` with irreducible transition kernel `T` is sent without delay over a
memoryless noisy channel `O` with feedback; minimising the discounted distortion is a Markov decision process (MDP) whose
state is the predictor (a probability vector on the source alphabet) and whose actions are the quantizers `Q : X → M`.
The abstract names three open questions: can this MDP be approximated by a finite-state one with a performance guarantee,
what regularity assumptions are required, and does Q-learning converge for the approximate MDP.

What this edition states. The answer of the paper to the first two questions, with its explicit rate: Corollary III.7
(which combines Theorem III.4 with the Dobrushin coefficient condition of Theorem III.5), due to Liam Cregg, Fady
Alajaji and Serdar Yuksel. Let `α = (1 - δ(T)) (2 - δ(O)) < 1`, with `δ` the Dobrushin coefficient. For each window
length `N` the finite MDP whose states are the last `N` pairs (channel output, quantizer) has an optimal stationary
policy, and every such policy, used in the true problem, has expected sub-optimality at most
`4 ‖d‖ α ^ N / (1 - β) ^ 2`, for every prior and every policy used in the first `N` steps to fill the window.
Consequently these finite window policies are near-optimal as `N` grows (second half of `main`).

Kind: a partial answer. NOT covered: the third question (almost sure convergence of the Q-learning iterates), the average
distortion criterion, the nearest neighbour quantization scheme, and the earlier theorem of Walrand and Varaiya and of
Wood, Linder and Yuksel that encoders which also remember past source symbols do no better than those of the MDP.

What the earlier statement got wrong: it was only the elementary fact that a sum of independent choices is minimised term
by term (the one-stage cost formula), which answers none of these questions.

Conventions. Histories and windows are lists of pairs (channel output, quantizer), NEWEST FIRST. All alphabets are finite.
Time is counted so that the first `N` steps fill the window and the cost is counted from then on, as in the paper (where
these are the steps `-N, ..., -1`). A policy of the true problem may use the whole history of outputs and quantizers,
which contains the policies depending on the predictor or on the pair (predictor `N` steps ago, window). The optimal cost
is the infimum over this larger class, so the bound is at least as strong as the one in the paper. Conditioning on an
output of probability zero gives the zero vector (`x / 0 = 0`); such outputs carry weight zero in every expectation.
-/

namespace OMA.S_arxiv_2310_06742_c2

/-- `K` is a stochastic kernel between finite sets: every row `K a` is a probability vector. -/
def IsKernel {α β : Type*} [Fintype β] (K : Matrix α β ℝ) : Prop :=
  ∀ a, K a ∈ stdSimplex ℝ β

/-- The Dobrushin coefficient `δ(K)` of a kernel between finite sets: the minimum over pairs of rows of the sum of the
entrywise minima of the two rows. -/
noncomputable def dobrushin {α β : Type*} [Fintype β] (K : Matrix α β ℝ) : ℝ :=
  ⨅ p : α × α, ∑ b, min (K p.1 b) (K p.2 b)

/-- Expectation in a controlled Markov chain with states `S`, actions `U`, driven by observations in the finite set `Y`:
in state `s` under action `u` the observation is `y` with probability `p s u y`, and the next state is `next s u y`.
`expect p next g t f s` is the expected value of `f` at the state reached after `t` steps from `s`, when the action in
each state `s'` is `g s'`. -/
def expect {S U Y : Type*} [Fintype Y] (p : S → U → Y → ℝ) (next : S → U → Y → S) (g : S → U) :
    ℕ → (S → ℝ) → S → ℝ
  | 0, f, s => f s
  | t + 1, f, s => ∑ y, p s (g s) y * expect p next g t f (next s (g s) y)

/-- The expected discounted cost `E [∑ t, β ^ t * c (s_t, g s_t)]` from the initial state `s` under the policy `g`. -/
noncomputable def discounted {S U Y : Type*} [Fintype Y] (p : S → U → Y → ℝ) (next : S → U → Y → S)
    (c : S → U → ℝ) (β : ℝ) (g : S → U) (s : S) : ℝ :=
  ∑' t : ℕ, β ^ t * expect p next g t (fun s' => c s' (g s')) s

section Coding

variable {X M Y A : Type*} [Fintype X] [Fintype Y]

/-- Probability that the channel output is `y` when the source symbol has law `π` and the quantizer `Q` is used. -/
def outProb (O : Matrix M Y ℝ) (π : X → ℝ) (Q : X → M) (y : Y) : ℝ :=
  ∑ x, O (Q x) y * π x

/-- The predictor recursion: condition the law `π` of the current symbol on the channel output `y` (Bayes' rule), then
apply the source kernel `T`. -/
noncomputable def update (T : Matrix X X ℝ) (O : Matrix M Y ℝ) (π : X → ℝ) (Q : X → M) (y : Y) : X → ℝ :=
  fun x' => ∑ x, T x x' * (O (Q x) y * π x / outProb O π Q y)

/-- The one-stage cost `c(π, Q)`: expected distortion of the current symbol when the decoder is optimal. -/
noncomputable def stageCost (O : Matrix M Y ℝ) (d : X → A → ℝ) (π : X → ℝ) (Q : X → M) : ℝ :=
  ∑ y, ⨅ a, ∑ x, d x a * O (Q x) y * π x

/-- The predictor obtained from the prior `μ` after the outputs and quantizers recorded in `h` (newest first). -/
noncomputable def belief (T : Matrix X X ℝ) (O : Matrix M Y ℝ) (μ : X → ℝ) (h : List (Y × (X → M))) : X → ℝ :=
  h.foldr (fun e π => update T O π e.2 e.1) μ

/-- Expected value of `f` at the history after `n` steps, for the source started with law `μ` and the policy `γ`, which
selects the next quantizer from the history of outputs and quantizers. -/
noncomputable def histExpect (T : Matrix X X ℝ) (O : Matrix M Y ℝ) (μ : X → ℝ) (γ : List (Y × (X → M)) → (X → M))
    (n : ℕ) (f : List (Y × (X → M)) → ℝ) : ℝ :=
  expect (fun h Q y => outProb O (belief T O μ h) Q y) (fun h Q y => (y, Q) :: h) γ n f []

/-- The true discounted cost `J_β(w, γ)`, where `w = (μ, h)`: the process has prior `μ` and has already produced the
history `h`; the cost is counted from now on, under the policy `γ`. -/
noncomputable def trueCost (T : Matrix X X ℝ) (O : Matrix M Y ℝ) (d : X → A → ℝ) (β : ℝ) (μ : X → ℝ)
    (γ : List (Y × (X → M)) → (X → M)) (h : List (Y × (X → M))) : ℝ :=
  discounted (fun h Q y => outProb O (belief T O μ h) Q y) (fun h Q y => (y, Q) :: h)
    (fun h Q => stageCost O d (belief T O μ h) Q) β γ h

/-- The optimal true discounted cost `J*_β(w)`, `w = (μ, h)`: the infimum over all policies. -/
noncomputable def optCost (T : Matrix X X ℝ) (O : Matrix M Y ℝ) (d : X → A → ℝ) (β : ℝ) (μ : X → ℝ)
    (h : List (Y × (X → M))) : ℝ :=
  ⨅ γ : List (Y × (X → M)) → (X → M), trueCost T O d β μ γ h

/-- The finite state space of the approximate MDP: windows of exactly `N` pairs (output, quantizer), newest first. -/
abbrev Window (X M Y : Type*) (N : ℕ) := {i : List (Y × (X → M)) // i.length = N}

/-- Slide the window: record the newest pair `e` and forget the oldest one. -/
def slide {N : ℕ} (i : Window X M Y N) (e : Y × (X → M)) : Window X M Y N :=
  ⟨(e :: i.1).take N, by simp [i.2]⟩

/-- The discounted cost of the stationary policy `g` in the finite MDP with states `Window X M Y N`: the unknown
predictor of `N` steps ago is replaced by the fixed law `ζ`, both in the transition probabilities and in the cost. -/
noncomputable def windowCost (T : Matrix X X ℝ) (O : Matrix M Y ℝ) (d : X → A → ℝ) (β : ℝ) (ζ : X → ℝ) {N : ℕ}
    (g : Window X M Y N → (X → M)) (i : Window X M Y N) : ℝ :=
  discounted (fun i Q y => outProb O (belief T O ζ i.1) Q y) (fun i Q y => slide i (y, Q))
    (fun i Q => stageCost O d (belief T O ζ i.1) Q) β g i

/-- `g` is an optimal policy of the finite MDP: it has the least discounted cost from every window. -/
def IsWindowOptimal (T : Matrix X X ℝ) (O : Matrix M Y ℝ) (d : X → A → ℝ) (β : ℝ) (ζ : X → ℝ) {N : ℕ}
    (g : Window X M Y N → (X → M)) : Prop :=
  ∀ (g' : Window X M Y N → (X → M)) (i : Window X M Y N), windowCost T O d β ζ g i ≤ windowCost T O d β ζ g' i

/-- The policy `g` of the finite MDP used in the true problem: apply `g` to the `N` newest entries of the history. (A
history shorter than `N`, which never occurs once the window is filled, is padded with an arbitrary fixed pair.) -/
noncomputable def extend [Nonempty M] [Nonempty Y] {N : ℕ} (g : Window X M Y N → (X → M)) :
    List (Y × (X → M)) → (X → M) :=
  fun h => g ⟨h.takeD N (Classical.arbitrary _), List.takeD_length _ _ _⟩

end Coding

/-- Corollary III.7 of the paper, and the near-optimality of finite window policies that it gives. -/
theorem main : ∀ {X M Y A : Type*} [Fintype X] [DecidableEq X] [Fintype M] [Fintype Y] [Fintype A]
    [Nonempty M] [Nonempty Y] [Nonempty A]
    (T : Matrix X X ℝ) (O : Matrix M Y ℝ) (d : X → A → ℝ) (β : ℝ) (ζ : X → ℝ)
    (hT : IsKernel T) (hirr : ∀ x x', ∃ n : ℕ, 0 < (T ^ n) x x') (hO : IsKernel O)
    (hd : ∀ x a, 0 ≤ d x a) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hζ : ζ ∈ stdSimplex ℝ X) (hinv : Matrix.vecMul ζ T = ζ)
    (hα : (1 - dobrushin T) * (2 - dobrushin O) < 1),
    (∀ N : ℕ,
      (∃ g : Window X M Y N → (X → M), IsWindowOptimal T O d β ζ g) ∧
      ∀ g : Window X M Y N → (X → M), IsWindowOptimal T O d β ζ g →
        ∀ μ ∈ stdSimplex ℝ X, ∀ γ : List (Y × (X → M)) → (X → M),
          histExpect T O μ γ N (fun h => |trueCost T O d β μ (extend g) h - optCost T O d β μ h|)
            ≤ 4 * (⨆ p : X × A, d p.1 p.2) / (1 - β) ^ 2 * ((1 - dobrushin T) * (2 - dobrushin O)) ^ N) ∧
    (∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ g : Window X M Y N → (X → M), IsWindowOptimal T O d β ζ g →
      ∀ μ ∈ stdSimplex ℝ X, ∀ γ : List (Y × (X → M)) → (X → M),
        histExpect T O μ γ N (fun h => |trueCost T O d β μ (extend g) h - optCost T O d β μ h|) ≤ ε) := by sorry

end OMA.S_arxiv_2310_06742_c2
