-- corrects: arxiv-2001.11011
import Mathlib

/-!
# Phase-locking on a Kuramoto ring: common frequency and the arc condition

Source: https://arxiv.org/abs/2001.11011
Credit: @pankajarm; the ring model and the bifurcation question are from Timothy Ferguson.

Oscillators sit on the ring `ZMod n`; oscillator `i` couples to `i + 1` with strength `K i ≥ 0`.
A phase-locked solution is a configuration `θ` rotating at common frequency `Ω`.
This is a partial, necessary-condition result: on a phase-locked solution, `Ω` is the mean natural
frequency, and for every arc of `m` consecutive oscillators starting at `i` the summed frequency deviation is at
most the sum of the two couplings leaving the arc, `K (i - 1) + K (i + m - 1)`. So phase-locking fails when
frequencies are far apart. The subcritical saddle-node and S-curve conjecture are not covered.
-/

namespace OMA.S_arxiv_2001_11011_c2

/-- `θ` is a phase-locked solution with common frequency `Ω` of the Kuramoto ring with natural frequencies
`ω` and couplings `K` (edge `i` joins `i` and `i + 1`). -/
def IsPhaseLocked (n : ℕ) (ω K θ : ZMod n → ℝ) (Ω : ℝ) : Prop :=
  ∀ i, ω i + K i * Real.sin (θ (i + 1) - θ i) + K (i - 1) * Real.sin (θ (i - 1) - θ i) = Ω

theorem main : ∀ (n : ℕ) [NeZero n] (ω K θ : ZMod n → ℝ) (Ω : ℝ),
    (∀ i, 0 ≤ K i) → IsPhaseLocked n ω K θ Ω →
    Ω = (∑ i, ω i) / n ∧
    ∀ (i : ZMod n) (m : ℕ),
      |∑ k ∈ Finset.range m, (ω (i + k) - Ω)| ≤ K (i - 1) + K (i + m - 1) := by sorry

end OMA.S_arxiv_2001_11011_c2
