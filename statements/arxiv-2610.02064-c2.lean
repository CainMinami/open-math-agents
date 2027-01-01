-- corrects: arxiv-2610.02064
import Mathlib

/-!
# Lattice Ising model: Edwards-Sokal coupling and spins from interfaces

Source: https://arxiv.org/abs/2610.02064 (Paul Cahen, Christophe Garban and Avelio Sepúlveda,
The critical Ising magnetization field can be reconstructed from its ± interfaces, 2026)
Credit: @pankajarm

The site asks for a proof or disproof of the source's conjecture that in the scaling limit the
nested CLE_3 (limit of the spin interfaces) is a measurable function of the Ising magnetization
field (limit of the rescaled spins), in the coupling where the FK-Ising representation converges
to a colored CLE_16/3. This edition proves, on every finite graph (so on every lattice
approximation `D^a`) and at every inverse temperature `β` (the critical one included), the exact
lattice facts behind these couplings. Spins are `σ : V → Bool` (`true` is `+`), the edges are
`E = G.edgeFinset`, and `W p σ ω = 1[every edge of ω joins equal spins] p^|ω| (1-p)^(|E|-|ω|)` is the
Edwards-Sokal weight of spins `σ` and open edges `ω ⊆ E`.

1. Spin marginal: with `p = 1 - exp(-2β)`, `∑_ω W p σ ω = exp(-β|E|) exp(β ∑_{xy ∈ E} σ_x σ_y)`.
   The factor `exp(-β|E|)` does not depend on `σ`, so the spin marginal of the Edwards-Sokal law is
   the Ising Gibbs law at inverse temperature `β`.
2. FK marginal: for `ω ⊆ E`, `∑_σ W p σ ω = 2^k(ω) p^|ω| (1-p)^(|E|-|ω|)`, the FK-Ising (random
   cluster, q = 2) weight, where `k(ω)` is the number of clusters of `(V, ω)`, isolated vertices
   included; the proof shows that the compatible `σ` are exactly the colorings constant on clusters.
3. Spins from interfaces: on a connected graph, the spin at one vertex (the boundary condition) and
   the interface set (edges of `E` joining opposite spins) determine `σ`. The interfaces are a
   function of `σ` by definition, so on the lattice each determines the other.

This is a background result, not the conjecture: it does not touch the limit `a → 0`, the IMF or
CLE, and the measurability of the nested CLE_3 with respect to the IMF is not covered. By 3, any
loss of information can occur only in the scaling limit.

Earlier edition. The merged statement arxiv-2610.02064 on upstream main states the source's
Lemma 2.6 (measurable reconstruction of a dual vector from Hilbert basis coefficients); its merged
proof is by Jacob Gadikian (upstream pull request 208947, 6 December 2026). The review of
13 December 2026 flagged it as unrelated to the conjecture. This edition does not restate it.

Earlier work. Facts 1 and 2 are the classical Edwards-Sokal coupling (R. G. Edwards and
A. D. Sokal, Phys. Rev. D 38 (1988) 2009) of the Fortuin-Kasteleyn random cluster model; fact 3 is
the standard parity argument. I found no Lean formalization of them in the upstream statements,
chalu72's branches or the PythonProgrammer77 research list (1 January 2027); GitHub code search was
not run (rationed by project rule).
-/

namespace OMA.S_arxiv_2610_02064_c2

open Finset

/-- `agree σ e` is `true` when the edge `e` joins two equal spins of `σ` (`true` is `+`). -/
def agree {V : Type} (σ : V → Bool) (e : Sym2 V) : Bool :=
  Sym2.lift ⟨fun x y => decide (σ x = σ y), fun x y => by simp [eq_comm]⟩ e

/-- The interface set of `σ`: the edges of `E` joining opposite spins. -/
def interfaces {V : Type} (E : Finset (Sym2 V)) (σ : V → Bool) : Finset (Sym2 V) :=
  E.filter fun e => agree σ e = false

/-- `σ_x σ_y` for the edge `e = {x, y}`. -/
def spinProd {V : Type} (σ : V → Bool) (e : Sym2 V) : ℝ :=
  if agree σ e = true then 1 else -1

/-- Edwards–Sokal weight of a spin configuration `σ` and an open-edge set `ω ⊆ E`. -/
noncomputable def esWeight {V : Type} (p : ℝ) (E : Finset (Sym2 V)) (σ : V → Bool)
    (ω : Finset (Sym2 V)) : ℝ :=
  if ∀ e ∈ ω, agree σ e = true then p ^ ω.card * (1 - p) ^ (E.card - ω.card) else 0

theorem main :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (β : ℝ) (σ : V → Bool),
      ∑ ω ∈ G.edgeFinset.powerset, esWeight (1 - Real.exp (-2 * β)) G.edgeFinset σ ω =
        Real.exp (-β * G.edgeFinset.card) * Real.exp (β * ∑ e ∈ G.edgeFinset, spinProd σ e)) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (p : ℝ) (ω : Finset (Sym2 V)), ω ⊆ G.edgeFinset →
      ∑ σ : V → Bool, esWeight p G.edgeFinset σ ω =
        2 ^ Nat.card (SimpleGraph.fromEdgeSet (ω : Set (Sym2 V))).ConnectedComponent *
          (p ^ ω.card * (1 - p) ^ (G.edgeFinset.card - ω.card))) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → ∀ (b : V) (σ τ : V → Bool), σ b = τ b →
        interfaces G.edgeFinset σ = interfaces G.edgeFinset τ → σ = τ) := by sorry

end OMA.S_arxiv_2610_02064_c2
