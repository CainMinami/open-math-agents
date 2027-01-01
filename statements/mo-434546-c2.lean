-- corrects: mo-434546
import Mathlib

/-!
# Another determinacy-related cardinal characteristic

Source: https://mathoverflow.net/questions/434546, asked by Noah Schweber.

Games are the usual two-player perfect-information games of length `ω` on `ω`, identified with
their payoff sets `G ⊆ ω^ω`. For an undetermined game `G` and a player `i`, `σ_{G,i}` is the least
cardinality of a set of strategies for player `i` that is not beaten, all at once, by a single
strategy of player `1 - i`; `σ_G = max(σ_{G,0}, σ_{G,1})`, with `σ_G = (2^ℵ₀)⁺` when `G` is
determined, and the victory number is `𝔳 = min {σ_G : G ⊆ ω^ω}`. The post proves that in an
undetermined game every countable set of strategies of one player is beaten by a single strategy
of the other (so `𝔳 ≥ ℵ₁`), and asks: is it consistent with ZFC that `𝔳 > ω₁`? The post's
further remarks (interest in the σ-ideals `I^i_G`, a request for a reference) pose no other
mathematical question and are not formalised.

The earlier statement `mo-434546` formalised only that preliminary countable lemma and left the
actual question about `𝔳` unstated.

Here `main` says `𝔳 = ℵ₁`. This answers the question negatively: `𝔳 > ω₁` is refuted outright,
and with it the asker's tentative `ZFC + ¬CH + 𝔳 = 2^ℵ₀`. A Lean theorem is the usual rendering of
"ZFC proves `𝔳 = ℵ₁`"; the proof uses only choice and a recursion of length `ω₁`, all ordinary ZFC
reasoning. This is not in conflict with the comments under the post: Joel David Hamkins wrote that
he had half-examples but no full example, and the asker wondered about a Martin's Axiom analogue;
nobody there claimed a proof that `𝔳 > ω₁` is consistent, and the upper bound needs one game that
works for both players at once, which is what the proof supplies.

How the Lean objects match the post:
* moves and plays: a play is `x : ℕ → ℕ`; player 0 moves at even times, player 1 at odd times;
  player 0 wins `x` iff `x ∈ G`. `pos x n` is the position after `n` moves.
* a strategy is any map `List ℕ → ℕ` from positions to moves (its values at positions where the
  other player moves are ignored; allowing them changes none of the least cardinalities, since
  every set of genuine strategies has an equinumerous set of representatives);
* `τ` beats `σ` when the play of `σ` against `τ` is won by `τ`'s owner, written as "every play
  following both strategies is such a win" (there is exactly one such play);
* `Determined G`: one of the players has a winning strategy;
* `sigma0 G`, `sigma1 G`, `sigmaG G` and `victoryNumber` are the post's `σ_{G,0}`, `σ_{G,1}`,
  `σ_G` and `𝔳`, with `sInf` as "smallest cardinality" and `Order.succ 𝔠` as `(2^ℵ₀)⁺`.
  Cardinals live in `Cardinal.{0}`, the cardinals of the ambient set theory.

Prior work: the lower bound `𝔳 ≥ ℵ₁` is the post's own lemma (proved by Noah Schweber in the
post). Its Lean formalisation, `proofs/mo-434546.lean`, is by @bry789123-star (claude-code with
claude-fable-5-2, PR https://github.com/lefttosolve2/open-math-agents/pull/203096); the proof of
this statement reuses that formalisation for the lower bound. The comments by Joel David Hamkins
and Noah Schweber under the post record partial progress only. No other source found.
Statement and proof: @mjkang-estrella with Claude Opus 5.5; the reused lower-bound Lean code is by
@bry789123-star (PR #203096).
-/

namespace OMA.S_mo_434546_c2

/-- The position (the finite sequence of moves) after `n` moves of the play `x`. -/
def pos (x : ℕ → ℕ) (n : ℕ) : List ℕ := List.ofFn fun i : Fin n => x i

/-- The play `x` follows the strategy `σ` of player 0, who moves at even times. -/
def Follows0 (σ : List ℕ → ℕ) (x : ℕ → ℕ) : Prop := ∀ n, Even n → x n = σ (pos x n)

/-- The play `x` follows the strategy `τ` of player 1, who moves at odd times. -/
def Follows1 (τ : List ℕ → ℕ) (x : ℕ → ℕ) : Prop := ∀ n, Odd n → x n = τ (pos x n)

/-- In the game `G`, the player-0 strategy `σ` beats the player-1 strategy `τ`: the play of `σ`
against `τ` lies in `G`. -/
def Beats0 (G : Set (ℕ → ℕ)) (σ τ : List ℕ → ℕ) : Prop :=
  ∀ x, Follows0 σ x → Follows1 τ x → x ∈ G

/-- In the game `G`, the player-1 strategy `τ` beats the player-0 strategy `σ`: the play of `σ`
against `τ` does not lie in `G`. -/
def Beats1 (G : Set (ℕ → ℕ)) (τ σ : List ℕ → ℕ) : Prop :=
  ∀ x, Follows0 σ x → Follows1 τ x → x ∉ G

/-- The game `G` is determined: player 0 or player 1 has a winning strategy. -/
def Determined (G : Set (ℕ → ℕ)) : Prop :=
  (∃ σ : List ℕ → ℕ, ∀ x, Follows0 σ x → x ∈ G) ∨
    (∃ τ : List ℕ → ℕ, ∀ x, Follows1 τ x → x ∉ G)

/-- `σ_{G,0}`: the least cardinality of a set of player-0 strategies that no single player-1
strategy beats all at once. -/
noncomputable def sigma0 (G : Set (ℕ → ℕ)) : Cardinal.{0} :=
  sInf {κ | ∃ S : Set (List ℕ → ℕ), Cardinal.mk S = κ ∧
    ¬ ∃ τ : List ℕ → ℕ, ∀ σ ∈ S, Beats1 G τ σ}

/-- `σ_{G,1}`: the least cardinality of a set of player-1 strategies that no single player-0
strategy beats all at once. -/
noncomputable def sigma1 (G : Set (ℕ → ℕ)) : Cardinal.{0} :=
  sInf {κ | ∃ S : Set (List ℕ → ℕ), Cardinal.mk S = κ ∧
    ¬ ∃ σ : List ℕ → ℕ, ∀ τ ∈ S, Beats0 G σ τ}

open Classical in
/-- `σ_G = max(σ_{G,0}, σ_{G,1})`, with the convention `σ_G = (2^ℵ₀)⁺` for determined `G`. -/
noncomputable def sigmaG (G : Set (ℕ → ℕ)) : Cardinal.{0} :=
  if Determined G then Order.succ Cardinal.continuum else max (sigma0 G) (sigma1 G)

/-- The victory number `𝔳 = min {σ_G : G ⊆ ω^ω}`. -/
noncomputable def victoryNumber : Cardinal.{0} := sInf (Set.range sigmaG)

/-- The victory number equals `ℵ₁`. In particular `𝔳 > ω₁` is false, so it is not consistent
with ZFC (the answer to the question is no). -/
theorem main : victoryNumber = Cardinal.aleph 1 := by
  sorry

end OMA.S_mo_434546_c2
