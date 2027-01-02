-- corrects: mo-466844
import Mathlib

/-!
Is there a sharp phase change on circuit error rate near the error correction threshold?,
https://mathoverflow.net/questions/466844
Credit: @pankajarm
Model of the parent statement: independent gate flips with probability `p`, and the value `q_p` is
`min over targets, max over simulators, min over inputs` of the success probability. Here the output of each
simulator passes through a last noisy gate: its output is `flip₀ xor core(x, other flips)`. Proved, for `p ∈ [0, 1]`:
`q_p ≤ max(p, 1 - p)`, for every target family, every family of cores and every size; so for `p ≤ 1/2` the success
probability never exceeds `1 - p` (fedja's last-gate argument in the comments). If every target is computed by some
noiseless core, then `q_p = 1 - p` for `p ≤ 1/2`, so the bound is attained.
This is a partial answer: it bounds `q` from above; the shape of `q` below this bound and quantum circuits are not
covered.
-/

namespace OMA.S_mo_466844_c2

open Finset

/-- Probability of an event under independent flips, each `true` with probability `p` (from the parent). -/
noncomputable def successProbability (p : ℝ) : (m : ℕ) → ((Fin m → Bool) → Bool) → ℝ
  | 0, event => if event Fin.elim0 then 1 else 0
  | m + 1, event =>
      (1 - p) * successProbability p m (fun flips => event (Fin.cons false flips)) +
        p * successProbability p m (fun flips => event (Fin.cons true flips))

/-- The target is chosen first, then the simulator, then the worst-case input (from the parent). -/
noncomputable def minimaxValue {m : ℕ} {Target Simulator Input : Type}
    [Fintype Target] [Fintype Simulator] [Fintype Input]
    [Nonempty Target] [Nonempty Simulator] [Nonempty Input]
    (target : Target → Input → Bool)
    (simulate : Simulator → Input → (Fin m → Bool) → Bool) (p : ℝ) : ℝ :=
  univ.inf' univ_nonempty fun a =>
    univ.sup' univ_nonempty fun b =>
      univ.inf' univ_nonempty fun x =>
        successProbability p m (fun flips => decide (target a x = simulate b x flips))

/-- Simulators whose output gate is noisy: flip `0` is the output gate's flip. -/
def lastNoisy {m : ℕ} {Simulator Input : Type} (core : Simulator → Input → (Fin m → Bool) → Bool) :
    Simulator → Input → (Fin (m + 1) → Bool) → Bool :=
  fun b x flips => xor (flips 0) (core b x (Fin.tail flips))

theorem main :
    ∀ (m : ℕ) (Target Simulator Input : Type)
      [Fintype Target] [Fintype Simulator] [Fintype Input]
      [Nonempty Target] [Nonempty Simulator] [Nonempty Input]
      (target : Target → Input → Bool) (core : Simulator → Input → (Fin m → Bool) → Bool) (p : ℝ),
      p ∈ Set.Icc 0 1 →
        minimaxValue target (lastNoisy core) p ≤ max p (1 - p) ∧
        (p ≤ 1 / 2 → (∀ a, ∃ b, ∀ x flips, core b x flips = target a x) →
          minimaxValue target (lastNoisy core) p = 1 - p) := by sorry

end OMA.S_mo_466844_c2
