import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R1.H1.R3 of step ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R1.H1
-- Credit: @Zauberio

/-!
# Worst-Case Second-Preimage / Pigeonhole Collision Search (PPP/PWPP) → Equal-Length NP Search Hardness (`R1.H2.R1.H2.R1.H1.R3`)

Reduces `OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1.H1` (existence of a polynomial-time
equal-length search relation `R` with no polynomial-time selector) to the existence of a
compressing polynomial-time function `h : List Bool → List Bool` (mapping every nonempty input
to a strictly shorter output, so pigeonhole collisions are guaranteed at every length `n ≥ 1`)
that is worst-case second-preimage hard (Papadimitriou 1994, `PPP` / `PWPP`): no polynomial-time
algorithm finds a distinct equal-length second preimage `w ≠ y` with `h w = h y` for every `y`
that admits one.

Taking `R (y, w) := decide (w ≠ y ∧ h w = h y)` directly encodes second-preimage search.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1_H1_R3

open ComplexityTheory

/-- Hard core: existence of a compressing polynomial-time function `h` (`(h x).length < x.length`
for `1 ≤ x.length`) that is worst-case second-preimage hard: every polynomial-time algorithm `S`
fails on some `y` that admits a distinct equal-length collision `w ≠ y` with `h w = h y`. -/
def H1 : Prop :=
  ∃ h : List Bool → List Bool, IsPolyTime h ∧
    (∀ x : List Bool, 1 ≤ x.length → (h x).length < x.length) ∧
    ∀ S : List Bool → List Bool, IsPolyTime S →
      ∃ y : List Bool, (∃ w : List Bool, w.length = y.length ∧ w ≠ y ∧ h w = h y) ∧
        ¬ ((S y).length = y.length ∧ S y ≠ y ∧ h (S y) = h y)

/-- Polynomial-time closure of second-preimage verification `(y, w) ↦ decide (w ≠ y ∧ h w = h y)`. -/
def H2 : Prop :=
  ∀ h : List Bool → List Bool, IsPolyTime h →
    IsPolyTime (fun p : List Bool × List Bool => decide (p.2 ≠ p.1 ∧ h p.2 = h p.1))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨h, hh, _, hhard⟩ hVer
  refine ⟨fun p => decide (p.2 ≠ p.1 ∧ h p.2 = h p.1), hVer h hh, ?_⟩
  intro S hS
  obtain ⟨y, ⟨w, hwlen, hwne, hweq⟩, hfail⟩ := hhard S hS
  refine ⟨y, ⟨w, hwlen, decide_eq_true ⟨hwne, hweq⟩⟩, ?_⟩
  rintro ⟨hSlen, hSok⟩
  obtain ⟨hne, heq⟩ := of_decide_eq_true hSok
  exact hfail ⟨hSlen, hne, heq⟩

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1_H1_R3
