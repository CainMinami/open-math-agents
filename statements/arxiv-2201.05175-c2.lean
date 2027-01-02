-- corrects: arxiv-2201.05175
import Mathlib

/-!
Stationary States of the One-Dimensional Discrete-Time Facilitated Symmetric Exclusion Process,
https://arxiv.org/abs/2201.05175, S. Goldstein, J. L. Lebowitz, E. R. Speer

Question: at high density the paper finds families of extremal translation invariant stationary states, one for each
"even density" r >= 1, and "conjecture that also at high density there are no other ETIS states" (Conjecture 5.3 and
Section 5.2, in the equivalent stack model).

Partial answer: the boundary value r = 1 of the even density, for all parity laws. We work in the stack model of the
paper, on the space X* of stack configurations with no two adjacent short (height <= 1) stacks, which carries all
states of density above 1 by Theorem 5.1 of the paper. Let m be a probability measure on configurations. We prove:
m is translation invariant, stationary, carried by X*, and has mean even part 1, if and only if m is the law of e + s,
where e is (2,0,2,0,...) or (0,2,0,2,...) with probability 1/2 each and s, independent of e, has a translation invariant
law on {0,1}^Z. So for r = 1 there are no states besides the family of the paper. The density of such a state is
1 + P(s_0 = 1), which fills [1, 2]. We also prove that the mean even part is at least 1 for every translation
invariant m carried by X*, so r = 1 is the extreme case.

What stays open: uniqueness for r > 1. The paper itself notes that (2,0,2,0,...) is the only even state for r = 1.

Model: the even part of a height h is 2 * (h / 2). Across each bond a particle goes from a tall stack to a short one; if
both are tall a fair coin decides; if both are short nothing moves (`flux`, `step`). Stationary means that one step
with independent fair coins preserves m. The translation to the exclusion process is not formalised.
The parent stated only that the dynamics preserves parities, not a uniqueness claim.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2201_05175_c2

open MeasureTheory

/-- Net number of particles moving from `k` to `k + 1`, for heights `x`, `y` at `k`, `k + 1` and coin `c`. -/
def flux (x y : ℕ) (c : Bool) : ℤ :=
  if x ≤ 1 ∧ y ≤ 1 then 0 else if x ≤ 1 then -1 else if y ≤ 1 then 1 else if c then 1 else -1

/-- One step of the symmetric stack model. -/
def step (n : ℤ → ℕ) (c : ℤ → Bool) : ℤ → ℕ := fun i =>
  (n i + flux (n (i - 1)) (n i) (c (i - 1)) - flux (n i) (n (i + 1)) (c i)).toNat

/-- Independent fair coins on the bonds. -/
noncomputable def coins : Measure (ℤ → Bool) := Measure.infinitePi fun _ => (PMF.uniformOfFintype Bool).toMeasure

def TransInv {A : Type} [MeasurableSpace A] (m : Measure (ℤ → A)) : Prop := m.map (fun n i => n (i + 1)) = m

def Stationary (m : Measure (ℤ → ℕ)) : Prop := (m.prod coins).map (fun p => step p.1 p.2) = m

/-- No two adjacent short stacks. -/
def XStar (n : ℤ → ℕ) : Prop := ∀ i, ¬ (n i ≤ 1 ∧ n (i + 1) ≤ 1)

/-- Mean of the even part of the height at the origin. -/
noncomputable def evenDensity (m : Measure (ℤ → ℕ)) : ENNReal := ∫⁻ n, ((2 * (n 0 / 2) : ℕ) : ENNReal) ∂m

/-- Height two on the sites whose parity is selected by `b`, height zero elsewhere, plus `s`. -/
def emb (b : Bool) (s : ℤ → Fin 2) : ℤ → ℕ := fun i => (if (Even i ↔ b = true) then 2 else 0) + (s i : ℕ)

/-- The law of `e + s`. -/
noncomputable def family (q : Measure (ℤ → Fin 2)) : Measure (ℤ → ℕ) :=
  (1 / 2 : ENNReal) • q.map (emb true) + (1 / 2 : ENNReal) • q.map (emb false)

theorem main :
    (∀ m : Measure (ℤ → ℕ), IsProbabilityMeasure m →
      ((TransInv m ∧ Stationary m ∧ (∀ᵐ n ∂m, XStar n) ∧ evenDensity m = 1) ↔
        ∃ q : Measure (ℤ → Fin 2), IsProbabilityMeasure q ∧ TransInv q ∧ m = family q)) ∧
    (∀ m : Measure (ℤ → ℕ), IsProbabilityMeasure m → TransInv m → (∀ᵐ n ∂m, XStar n) → 1 ≤ evenDensity m) ∧
    ∀ q : Measure (ℤ → Fin 2), IsProbabilityMeasure q →
      IsProbabilityMeasure (family q) ∧ ∫⁻ n, (n 0 : ENNReal) ∂(family q) = 1 + q {s | s 0 = 1} := by sorry

end OMA.S_arxiv_2201_05175_c2
